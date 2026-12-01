import certificates.ListGame

/-! A certified coloring for a low-degree fiber across a move outside it. -/
namespace Recolor.Fiber
open ListGame
variable {X R : Type} {P : Patch X R}

structure Board (P : Patch X R) where
  vertices : List X
  covers : ∀ x, x ∈ vertices
  adj : X → X → Bool
  inner : ∀ x y, P.inner x y → x ≠ y ∧ adj x y = true
  outside : X → List R
  cross : ∀ x r, P.cross x r → r ∈ outside x

def Common (P : Patch X R) (ρ σ : R → Color) := ∃ a, P.Phi ρ a ∧ P.Phi σ a

def Buffer (P : Patch X R) (allowed : X → R → Bool) (ρ σ : R → Color) : Prop :=
  Common P ρ σ ∨ ∃ x r a b, allowed x r = true ∧
    (∀ t, t ≠ r → σ t = ρ t) ∧ ρ r ≠ σ r ∧ a x = σ r ∧ b x = ρ r ∧
    (∀ z, z ≠ x → b z = a z) ∧ P.Phi ρ a ∧ P.Phi σ b

namespace Board
variable (B : Board P) [DecidableEq X] [DecidableEq R]

def ordinary (ρ : R → Color) (x : X) := (B.outside x).map ρ

def bans (ρ σ : R → Color) (r : R) (x : X) :=
  B.ordinary ρ x ++ (if r ∈ B.outside x then [σ r] else [])

def singleBound (r : R) (x : X) :=
  6 - ((B.outside x).length + (if r ∈ B.outside x then 1 else 0))

def swapBound (r t : R) (x : X) :=
  let n := B.outside x
  6 - (n.length + (if n.contains r != n.contains t then 1 else 0))

def enough (V : List X) (k : X → Nat) := check B.adj V.length V k

def singleCheck (allowed : X → R → Bool) (r : R) : Bool :=
  let V := B.vertices
  let k := B.singleBound r
  B.enough V k || V.any fun y => allowed y r && (B.outside y).contains r &&
    (V.all fun z => !neighbor B.adj y z || (B.outside z).contains r) &&
    B.enough V (fun x => if x = y then 6 - (B.outside x).length else k x) &&
    B.enough (without V y) k

def swapCheck (r t : R) := B.enough B.vertices (B.swapBound r t)

theorem lists_from_bans {V : List X} {k : X → Nat} (f : X → List Color)
    (h : B.enough V k = true) (lim : ∀ x ∈ V, k x ≤ 6 - (f x).length) :
    ∃ (a : X → Color), (∀ x ∈ V, a x ∉ f x) ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → B.adj x y = true → a x ≠ a y := by
  have nd : (List.finRange 6).Nodup := by decide
  let L : Lists X := fun x => prune (List.finRange 6) (f x)
  have budget : goodLists V k L := by
    intro x hx
    refine ⟨prune_nodup nd _, ?_⟩
    have lb := prune_length (List.finRange 6) (f x)
    rw [List.length_finRange] at lb
    have cap := lim x hx
    dsimp [L]; omega
  obtain ⟨a,ha,good⟩ := check_sound h L budget
  exact ⟨a,fun x hx => ((mem_prune nd _).mp (ha x hx)).2,good⟩

private theorem common_from {k : X → Nat} {ρ σ : R → Color} (f : X → List Color)
    (ok : B.enough B.vertices k = true)
    (lim : ∀ x ∈ B.vertices, k x ≤ 6 - (f x).length)
    (old : ∀ x r, P.cross x r → ρ r ∈ f x) (new : ∀ x r, P.cross x r → σ r ∈ f x) :
    Common P ρ σ := by
  obtain ⟨a,h,proper⟩ := B.lists_from_bans f ok lim
  have inn : ∀ x y, P.inner x y → a x ≠ a y := fun x y e =>
    proper x (B.covers x) y (B.covers y) (B.inner x y e).1 (B.inner x y e).2
  exact ⟨a,⟨inn,fun x r e eq => h x (B.covers x) (by rw [eq]; exact old x r e)⟩,
    ⟨inn,fun x r e eq => h x (B.covers x) (by rw [eq]; exact new x r e)⟩⟩

private theorem bans_size (ρ σ : R → Color) (r : R) (x : X) :
    B.singleBound r x = 6 - (B.bans ρ σ r x).length := by
  by_cases h : r ∈ B.outside x <;> simp [singleBound,bans,ordinary,h]

private theorem bans_old (ρ σ : R → Color) (r : R) {x : X} {t : R}
    (mem : t ∈ B.outside x) : ρ t ∈ B.bans ρ σ r x :=
  List.mem_append_left _ (List.mem_map_of_mem mem)

private theorem bans_new (ρ σ : R → Color) (r : R) (same : ∀ t, t ≠ r → σ t = ρ t)
    {x : X} {t : R} (mem : t ∈ B.outside x) : σ t ∈ B.bans ρ σ r x := by
  by_cases h : t = r
  · subst t; simp [bans,mem]
  · rw [same t h]; exact B.bans_old ρ σ r mem

theorem swap_sound {r t : R} (ok : B.swapCheck r t = true)
    (ρ σ : R → Color) (left : σ r = ρ t) (right : σ t = ρ r)
    (same : ∀ v, v ≠ r → v ≠ t → σ v = ρ v) : Common P ρ σ := by
  let f (x : X) := B.ordinary ρ x ++
    (if r ∈ B.outside x then (if t ∈ B.outside x then [] else [ρ t])
     else (if t ∈ B.outside x then [ρ r] else []))
  apply B.common_from f ok
  · intro x _
    by_cases hr : r ∈ B.outside x <;> by_cases ht : t ∈ B.outside x <;>
      simp [f,ordinary,swapBound,hr,ht]
  · exact fun x v e => List.mem_append_left _ (List.mem_map_of_mem (B.cross x v e))
  · intro x v e
    have mem := B.cross x v e
    by_cases hr : v = r
    · subst v; rw [left]
      by_cases ht : t ∈ B.outside x
      · exact List.mem_append_left _ (List.mem_map_of_mem ht)
      · simp [f,mem,ht]
    · by_cases ht : v = t
      · subst v; rw [right]
        by_cases hr' : r ∈ B.outside x
        · exact List.mem_append_left _ (List.mem_map_of_mem hr')
        · simp [f,mem,hr']
      · rw [same v hr ht]; exact List.mem_append_left _ (List.mem_map_of_mem mem)

private def others (ρ : R → Color) (y : X) (r : R) : List Color :=
  ((B.outside y).erase r).map ρ

private theorem others_mem (ρ : R → Color) (y : X) (r t : R) (hr : t ≠ r)
    (e : t ∈ B.outside y) : ρ t ∈ B.others ρ y r :=
  List.mem_map_of_mem ((List.mem_erase_of_ne hr).mpr e)

private theorem bonus {ρ σ : R → Color} {r : R} {y : X}
    (same : ∀ t, t ≠ r → σ t = ρ t) (mem : r ∈ B.outside y)
    (ok : B.enough B.vertices (fun x => if x = y then 6 - (B.outside x).length
      else B.singleBound r x) = true)
    (dup : ρ r ∈ B.others ρ y r ∨ σ r ∈ B.others ρ y r) : Common P ρ σ := by
  let rest := B.others ρ y r
  let extra := if ρ r ∈ rest then σ r else ρ r
  let f (x : X) := if x = y then extra :: rest else B.bans ρ σ r x
  have hr : ρ r ∈ extra :: rest := by
    by_cases h : ρ r ∈ rest <;> simp [extra,h]
  have hs : σ r ∈ extra :: rest := by
    by_cases h : ρ r ∈ rest
    · simp [extra,h]
    · exact List.mem_cons_of_mem _ (dup.resolve_left h)
  apply B.common_from f ok
  · intro x _
    by_cases xy : x = y
    · subst x
      have pos := List.length_pos_of_mem mem
      simp [f,rest,others,List.length_erase_of_mem mem]
      omega
    · simp only [f,if_neg xy]; exact Nat.le_of_eq (B.bans_size ρ σ r x)
  · intro x t e
    by_cases xy : x = y
    · subst x; simp only [f,if_pos rfl]
      by_cases tr : t = r
      · exact tr ▸ hr
      · exact List.mem_cons_of_mem _ (B.others_mem ρ y r t tr (B.cross y t e))
    · simp [f,xy,B.bans_old ρ σ r (B.cross x t e)]
  · intro x t e
    by_cases xy : x = y
    · subst x; simp only [f,if_pos rfl]
      by_cases tr : t = r
      · exact tr ▸ hs
      · rw [same t tr]; exact List.mem_cons_of_mem _ (B.others_mem ρ y r t tr (B.cross y t e))
    · simp [f,xy,B.bans_new ρ σ r same (B.cross x t e)]

theorem single_sound (allowed : X → R → Bool) {r : R} (ok : B.singleCheck allowed r = true)
    (ρ σ : R → Color) (changed : ρ r ≠ σ r) (same : ∀ t, t ≠ r → σ t = ρ t) :
    Buffer P allowed ρ σ := by
  simp only [singleCheck, Bool.or_eq_true] at ok
  rcases ok with ok | special
  · exact Or.inl (B.common_from (B.bans ρ σ r) ok (fun x _ => Nat.le_of_eq (B.bans_size ρ σ r x))
      (fun x t e => B.bans_old ρ σ r (B.cross x t e))
      (fun x t e => B.bans_new ρ σ r same (B.cross x t e)))
  simp only [List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at special
  obtain ⟨y,_,⟨⟨⟨edge,mem⟩,cover⟩,plus⟩,rem⟩ := special
  by_cases dup : ρ r ∈ B.others ρ y r ∨ σ r ∈ B.others ρ y r
  · exact Or.inl (B.bonus same mem plus dup)
  obtain ⟨u,allowedU,proper⟩ := B.lists_from_bans (B.bans ρ σ r) rem
    (fun x _ => Nat.le_of_eq (B.bans_size ρ σ r x))
  let a := fun x => if x = y then σ r else u x
  let b := fun x => if x = y then ρ r else u x
  have inV {x : X} (hx : x ≠ y) : x ∈ without B.vertices y := by
    simp [without,B.covers x,hx]
  have both {z : X} (ne : z ≠ y) (hz : neighbor B.adj y z = true) :
      u z ≠ ρ r ∧ u z ≠ σ r := by
    have rz := cover z (B.covers z)
    simp [hz] at rz
    exact ⟨fun e => allowedU z (inV ne) (by rw [e]; exact B.bans_old ρ σ r rz),
      fun e => allowedU z (inV ne) (by rw [e]; exact B.bans_new ρ σ r same rz)⟩
  have innerOK (c : Color) (one : c = ρ r ∨ c = σ r) :
      ∀ v w, P.inner v w → (if v = y then c else u v) ≠ (if w = y then c else u w) := by
    intro v w e
    obtain ⟨ne,adj⟩ := B.inner v w e
    by_cases vy : v = y
    · subst v
      have ref := both (Ne.symm ne) (by simp [neighbor,ne,adj])
      rcases one with eq|eq
      · simpa [Ne.symm ne,eq] using Ne.symm ref.1
      · simpa [Ne.symm ne,eq] using Ne.symm ref.2
    · by_cases wy : w = y
      · subst w
        have ref := both ne (by simp [neighbor,Ne.symm ne,adj])
        rcases one with eq|eq
        · simpa [vy,eq] using ref.1
        · simpa [vy,eq] using ref.2
      · simpa [vy,wy] using proper v (inV vy) w (inV wy) ne adj
  refine Or.inr ⟨y,r,a,b,edge,same,changed,by simp [a],by simp [b],
    fun z h => by simp [a,b,h], ⟨innerOK _ (Or.inr rfl),?_⟩, ⟨innerOK _ (Or.inl rfl),?_⟩⟩
  · intro z t e
    by_cases zy : z = y
    · subst z
      by_cases tr : t = r
      · simpa [a,tr] using Ne.symm changed
      · have h := B.others_mem ρ y r t tr (B.cross y t e)
        intro eq
        have h' : σ r = ρ t := by simpa [a] using eq
        exact dup (Or.inr (by rw [h']; exact h))
    · intro eq
      exact allowedU z (inV zy) (by rw [show u z = ρ t by simpa [a,zy] using eq]
                                    exact B.bans_old ρ σ r (B.cross z t e))
  · intro z t e
    by_cases zy : z = y
    · subst z
      by_cases tr : t = r
      · simpa [b,tr] using changed
      · have h := B.others_mem ρ y r t tr (B.cross y t e)
        intro eq
        have h' : ρ r = ρ t := by simpa [b,same t tr] using eq
        exact dup (Or.inl (by rw [h']; exact h))
    · intro eq
      exact allowedU z (inV zy) (by rw [show u z = σ t by simpa [b,zy] using eq]
                                    exact B.bans_new ρ σ r same (B.cross z t e))

end Board
end Recolor.Fiber
