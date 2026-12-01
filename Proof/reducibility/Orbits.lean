import reducibility.Sort
import reducibility.Signatures
import reducibility.FromPlan

/-! Dynamic enumeration of ring signatures up to a global permutation of the
six colors. One decision for a ring vertex inserts its incidence bit mask into
the column of its color; sorting merges equivalent states. -/
namespace Recolor.Orbits
open Recolor.Catalog

abbrev Key := List Nat

def col (k : Key) (c : Color) : Nat := k[c.val]?.getD 0

def order (f : Color → Nat) : List Color :=
  Reflect.sort (fun i j => f i ≤ f j) (List.finRange 6)

theorem order_perm (f : Color → Nat) : (order f).Perm (List.finRange 6) :=
  Reflect.sort_perm _ _

private theorem order_size (f : Color → Nat) : (order f).length = 6 := by
  simpa using (order_perm f).length_eq

def name (f : Color → Nat) (i : Color) : Color :=
  (order f).get ⟨i.val, by rw [order_size]; exact i.isLt⟩

private theorem name_onto (f : Color → Nat) (c : Color) : ∃ i, name f i = c := by
  have h : c ∈ order f := (order_perm f).mem_iff.mpr (mem_finRange c)
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  have hi6 : i < 6 := (order_size f) ▸ hi
  exact ⟨⟨i,hi6⟩,e⟩

private theorem name_inj (f : Color → Nat) {i j : Color} (he : name f i = name f j) : i = j := by
  have nd : (order f).Nodup := (order_perm f).nodup_iff.mpr (by decide)
  have pw := List.pairwise_iff_getElem.mp nd
  have len := order_size f
  apply Fin.ext
  apply Classical.byContradiction
  intro ne
  by_cases lt : i.val < j.val
  · exact pw i.val j.val (by omega) (by omega) lt he
  · exact pw j.val i.val (by omega) (by omega) (by omega) he.symm

noncomputable def sortPerm (f : Color → Nat) : PalettePermutation where
  toFun := name f
  invFun := fun c => Classical.choose (name_onto f c)
  leftInv := fun c => name_inj f (Classical.choose_spec (name_onto f (name f c)))
  rightInv := fun c => Classical.choose_spec (name_onto f c)

def sortedKey (f : Color → Nat) : Key := (order f).map f

theorem col_sorted (f : Color → Nat) (c : Color) : col (sortedKey f) c = f ((sortPerm f).toFun c) := by
  have h : c.val < (order f).length := by rw [order_size]; exact c.isLt
  simp [col,sortedKey,sortPerm,name,List.getElem?_map,List.getElem?_eq_getElem h]

def insertAt (f : Color → Nat) (c : Color) (m : Nat) (d : Color) : Nat :=
  if d = c then f d ||| m else f d

def branches (k : Key) (m : Nat) : List Key :=
  (List.finRange 6).map fun d => sortedKey (insertAt (col k) d m)

def dropRepeated (prev : Key) : List Key → List Key
  | [] => []
  | k::ks => if k == prev then dropRepeated prev ks else k :: dropRepeated k ks

theorem dropRepeated_mem {k : Key} (p : Key) (ks : List Key) (h : k ∈ ks) :
    k = p ∨ k ∈ dropRepeated p ks := by
  induction ks generalizing p with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a ks ih =>
    by_cases e : a = p
    · subst a
      simp only [dropRepeated,beq_self_eq_true,if_true]
      exact (List.mem_cons.mp h).elim Or.inl (fun hk => ih p hk)
    · simp [dropRepeated,e]
      rcases List.mem_cons.mp h with eq | tail
      · exact Or.inr (Or.inl eq)
      · exact Or.inr (ih a tail)

def uniqueRows (ks : List Key) : List Key :=
  match Reflect.sort (fun a b => decide (a ≤ b)) ks with
  | [] => []
  | h::t => h :: dropRepeated h t

theorem uniqueRows_mem {k : Key} {ks : List Key} (h : k ∈ ks) : k ∈ uniqueRows ks := by
  have h' := (Reflect.sort_perm (fun a b => decide (a ≤ b)) ks).mem_iff.mpr h
  unfold uniqueRows
  split <;> rename_i eq
  · rw [eq] at h'; exact False.elim (List.not_mem_nil h')
  · rw [eq] at h'
    exact (List.mem_cons.mp h').elim (fun he => List.mem_cons.mpr (Or.inl he))
      (fun hm => List.mem_cons.mpr (dropRepeated_mem _ _ hm))

def next (rows : List Key) (m : Nat) : List Key :=
  uniqueRows (rows.flatMap (fun k => branches k m))

theorem next_mem {rows : List Key} {m : Nat} {k : Key} (hk : k ∈ rows) (c : Color) :
    sortedKey (insertAt (col k) c m) ∈ next rows m := by
  apply uniqueRows_mem
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨c,mem_finRange c,rfl⟩⟩

def keys : List Nat → List Key
  | [] => [[0,0,0,0,0,0]]
  | m :: ms => if m = 0 then keys ms else next (keys ms) m

def actual {R : Type} (tag : R → Nat) (ρ : R → Color) : List R → Color → Nat
  | [] => fun _ => 0
  | r :: rs => insertAt (actual tag ρ rs) (ρ r) (tag r)

def Represents (k : Key) (f : Color → Nat) : Prop :=
  ∃ π : PalettePermutation, ∀ c, col k c = f (π.toFun c)

theorem coverage {R : Type} (tag : R → Nat) (ρ : R → Color) (rs : List R) :
    ∃ k ∈ keys (rs.map tag), Represents k (actual tag ρ rs) := by
  induction rs with
  | nil =>
    refine ⟨[0,0,0,0,0,0], List.mem_cons_self, ⟨⟨id,id,fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
    exact (by decide : ∀ c : Color, col [0,0,0,0,0,0] c = 0)
  | cons r rs ih =>
    obtain ⟨k, hk, π, eq⟩ := ih
    by_cases empty : tag r = 0
    · refine ⟨k, by simpa [keys,empty] using hk, π, ?_⟩
      intro c
      simp [actual,insertAt,empty,eq]
    let j := π.invFun (ρ r)
    let f := insertAt (col k) j (tag r)
    let τ := sortPerm f
    refine ⟨sortedKey f, by simpa [keys,empty,f] using next_mem (m := tag r) hk j,
      ⟨fun c => π.toFun (τ.toFun c), fun c => τ.invFun (π.invFun c),
       fun c => by rw [π.leftInv,τ.leftInv], fun c => by rw [τ.rightInv,π.rightInv]⟩, ?_⟩
    intro c
    rw [col_sorted]
    let d := τ.toFun c
    change insertAt (col k) j (tag r) d = insertAt (actual tag ρ rs) (ρ r) (tag r) (π.toFun d)
    have eqj : π.toFun j = ρ r := π.rightInv _
    by_cases same : d = j
    · simp [insertAt,same,eqj,eq]
    · have ne : π.toFun d ≠ ρ r := fun he => same (π.injective (he.trans eqj.symm))
      simp [insertAt,same,ne,eq]

theorem actual_bit {R : Type} (tag : R → Nat) (ρ : R → Color) (rs : List R) (c : Color) (i : Nat) :
    (actual tag ρ rs c).testBit i = true ↔ ∃ r ∈ rs, ρ r = c ∧ (tag r).testBit i = true := by
  induction rs with
  | nil => simp [actual,Nat.zero_testBit]
  | cons r rs ih =>
    by_cases eq : c = ρ r
    · subst c; simp [actual,insertAt,Nat.testBit_or,ih,or_comm]
    · simp [actual,insertAt,eq,Ne.symm eq,ih]

end Recolor.Orbits
