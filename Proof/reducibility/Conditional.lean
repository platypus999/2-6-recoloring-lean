import reducibility.Dominance

namespace Recolor.Orbits
open Recolor.Catalog

def idPerm : PalettePermutation := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def compPerm (p q : PalettePermutation) : PalettePermutation :=
  ⟨fun c => p.toFun (q.toFun c), fun c => q.invFun (p.invFun c),
    fun c => by rw [p.leftInv,q.leftInv], fun c => by rw [q.rightInv,p.rightInv]⟩

def flip (a b x : Color) : Color := if x = a then b else if x = b then a else x

theorem flip_twice (a b x : Color) : flip a b (flip a b x) = x := by
  by_cases ab : a = b
  · subst b; by_cases xa : x = a <;> simp [flip,xa]
  · by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [flip]

def flipPerm (a b : Color) : PalettePermutation :=
  ⟨flip a b,flip a b,flip_twice a b,flip_twice a b⟩

def six (f : Color → Nat) : Key := List.ofFn f

@[simp] theorem col_six (f : Color → Nat) (c : Color) : col (six f) c = f c := by
  change ((List.ofFn f)[c.val]?).getD 0 = f c
  rw [List.getElem?_ofFn]
  simp only [c.isLt,dif_pos,Option.getD_some]

/-- Adjacent comparisons only exchange columns carrying the same mask in the
primary row. This normalizes the remaining color symmetry under conditioning. -/
def compareAt (primary : Key) (k : Key) (a b : Color) : Key :=
  if col primary a = col primary b ∧ col k b < col k a then six (fun c => col k (flip a b c)) else k

def sortOps : List (Color × Color) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(0,1),(1,2),(2,3),(3,4),
   (0,1),(1,2),(2,3),(0,1),(1,2),(0,1)]

def preserves (primary : Key) (π : PalettePermutation) : Prop :=
  ∀ c, col primary (π.toFun c) = col primary c

theorem normalized_sound (p : Key) (ops : List (Color × Color)) (k : Key) :
    ∃ π : PalettePermutation, preserves p π ∧ ∀ c,
      col (ops.foldl (fun z e => compareAt p z e.1 e.2) k) c = col k (π.toFun c) := by
  induction ops generalizing k with
  | nil => exact ⟨idPerm,fun _ => rfl,fun _ => rfl⟩
  | cons ab ops ih =>
    obtain ⟨a,b⟩ := ab
    obtain ⟨q,hq,qeq⟩ := ih (compareAt p k a b)
    by_cases sw : col p a = col p b ∧ col k b < col k a
    · refine ⟨compPerm (flipPerm a b) q,?_,?_⟩
      · intro c
        change col p (flip a b (q.toFun c)) = col p c
        rw [←hq c]
        by_cases x : q.toFun c = a <;> by_cases y : q.toFun c = b <;>
          simp_all [flip,sw.1]
      · intro c
        change col (ops.foldl _ (compareAt p k a b)) c = _
        rw [qeq]
        simp [compareAt,sw,compPerm,flipPerm]
    · refine ⟨q,hq,?_⟩
      intro c
      change col (ops.foldl _ (compareAt p k a b)) c = _
      simpa [compareAt,sw] using qeq c

def normalize (p : Key) (f : Color → Nat) : Key :=
  sortOps.foldl (fun z e => compareAt p z e.1 e.2) (six f)

/-- A primary incidence mask can be assigned only to a column containing it. -/
def acceptsMask (p tag : Nat) := (p &&& tag) == tag

def restrictedStep (p : Key) (rows : List Key) (a b : Nat) : List Key :=
  if b = 0 then rows else
  let all := rows.flatMap fun k =>
    ((List.finRange 6).filter (fun c => acceptsMask (col p c) a)).map
      (fun c => normalize p (insertAt (col k) c b))
  uniqueRows all

def restricted (p : Key) : List (Nat × Nat) → List Key
  | [] => [[0,0,0,0,0,0]]
  | (a,b)::xs => restrictedStep p (restricted p xs) a b

theorem restricted_coverage {R : Type} (p : Key) (a b : R → Nat) (ρ : R → Color)
    (rs : List R) (within : ∀ r ∈ rs, acceptsMask (col p (ρ r)) (a r) = true) :
    ∃ k ∈ restricted p (rs.map (fun r => (a r,b r))), ∃ π : PalettePermutation,
        preserves p π ∧ ∀ c, col k c = actual b ρ rs (π.toFun c) := by
  induction rs with
  | nil =>
    exact ⟨_, List.mem_cons_self,idPerm,fun _ => rfl,
      (by decide : ∀ c : Color, col [0,0,0,0,0,0] c = 0)⟩
  | cons r rs ih =>
    obtain ⟨k,hk,π,hp,eq⟩ := ih (fun y hy => within y (List.mem_cons_of_mem _ hy))
    by_cases zero : b r = 0
    · refine ⟨k, by simpa [restricted,restrictedStep,zero] using hk,π,hp,?_⟩
      intro c; simp [actual,insertAt,zero,eq]
    let j := π.invFun (ρ r)
    let f := insertAt (col k) j (b r)
    obtain ⟨q,hq,h⟩ := normalized_sound p sortOps (six f)
    refine ⟨normalize p f,?_,compPerm π q,?_,?_⟩
    · simp only [List.map_cons,restricted,restrictedStep,zero,if_false]
      apply uniqueRows_mem
      apply List.mem_flatMap.mpr
      refine ⟨k,hk,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨mem_finRange j,?_⟩,rfl⟩⟩
      have pj : π.toFun j = ρ r := π.rightInv _
      have key : col p j = col p (ρ r) := (hp j).symm.trans (congrArg (col p) pj)
      rw [key]; exact within r List.mem_cons_self
    · intro c; exact (hp _).trans (hq c)
    · intro c
      change col (sortOps.foldl _ (six f)) c = _
      rw [h,col_six]
      let d := q.toFun c
      change insertAt (col k) j (b r) d = insertAt (actual b ρ rs) (ρ r) (b r) (π.toFun d)
      have pj : π.toFun j = ρ r := π.rightInv _
      by_cases same : d = j
      · simp [insertAt,same,pj,eq]
      · have ne : π.toFun d ≠ ρ r := fun he => same (π.injective (he.trans pj.symm))
        simp [insertAt,same,ne,eq]

def uniq (ks : List Key) : List Key := uniqueRows ks

def conditionedRows (s : Drawing) (first bad second : List Nat) : List Key :=
  let rings := List.finRange s.boundary.length
  let pairs := rings.map (fun r => (tag s first r,tag s second r))
  uniq ((restricted bad pairs).map (fun k => sortedKey (col k)))

/-- The primary row bounds the second enumeration even though all boundary
assignments, including improper ones, remain quantified in the conclusion. -/
theorem conditioned_sound (s : Drawing) (first bad second : List Nat) (ρ : s.R → Color)
    (π : PalettePermutation) (firstHit : ∀ (i : Fin first.length) (c : Color),
      (col bad c).testBit i.val = true ↔ ∃ r, r ∈ s.ringNeighbors (first.get i) ∧ ρ r = π.toFun c) :
    ∃ k ∈ conditionedRows s first bad second, ∃ τ : PalettePermutation,
      ∀ i : Fin second.length, ∀ c, (col k c).testBit i.val = true ↔
        ∃ r, r ∈ s.ringNeighbors (second.get i) ∧ ρ r = τ.toFun c := by
  let norm := π.invFun ∘ ρ
  have bound : ∀ r : s.R, acceptsMask (col bad (norm r)) (tag s first r) = true := by
    intro r
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases on : (tag s first r).testBit j = true
    · have mem := (bitMask_bit _ j).mp on
      obtain ⟨i,_,ij⟩ := List.mem_map.mp mem
      subst j
      have one := (firstHit i (norm r)).mpr ⟨r,(tag_bit s first r i).mp on,(π.rightInv _).symm⟩
      simp [one,on]
    · simp [Bool.eq_false_iff.mpr on]
  obtain ⟨k,hk,τ,_,eq⟩ := restricted_coverage bad (tag s first) (tag s second) norm
    (List.finRange s.boundary.length) (fun r _ => bound r)
  let q := sortPerm (col k)
  refine ⟨sortedKey (col k), ?_, compPerm π (compPerm τ q), ?_⟩
  · exact uniqueRows_mem (List.mem_map.mpr ⟨k,hk,rfl⟩)
  · intro i c
    rw [col_sorted,eq,actual_bit]
    constructor
    · rintro ⟨r,_,hr,hit⟩
      exact ⟨r,(tag_bit s second r i).mp hit,
        (π.rightInv _).symm.trans (congrArg π.toFun hr)⟩
    · rintro ⟨r,hit,hr⟩
      exact ⟨r,mem_finRange r,
        (congrArg π.invFun hr).trans (π.leftInv _), (tag_bit s second r i).mpr hit⟩

end Recolor.Orbits
