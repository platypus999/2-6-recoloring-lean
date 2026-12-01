import reducibility.Orbits

namespace Recolor.Orbits
open Recolor.Peel Recolor.Catalog

def bitMask (xs : List Nat) : Nat := xs.foldr (fun i t => 2^i ||| t) 0

theorem bitMask_bit (xs : List Nat) (i : Nat) : (bitMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bitMask,Nat.zero_testBit]
  | cons x xs ih =>
    change (2^x ||| bitMask xs).testBit i = true ↔ i ∈ x :: xs
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def tag (s : Drawing) (labels : List Nat) (r : s.R) : Nat :=
  bitMask (((List.finRange labels.length).filter (fun i => (s.ringNeighbors (labels.get i)).contains r)).map Fin.val)

theorem tag_bit (s : Drawing) (labels : List Nat) (r : s.R) (i : Fin labels.length) :
    (tag s labels r).testBit i.val = true ↔ r ∈ s.ringNeighbors (labels.get i) := by
  rw [tag,bitMask_bit]
  constructor
  · intro h
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp h
    have ji : j = i := Fin.ext eq
    subst j
    exact List.contains_iff_mem.mp (List.mem_filter.mp mem).2
  · intro h
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨mem_finRange i,List.contains_iff_mem.mpr h⟩,rfl⟩

def rows (s : Drawing) (labels : List Nat) : List Key :=
  keys ((List.finRange s.boundary.length).map (tag s labels))

theorem all_rows (s : Drawing) (labels : List Nat) (ρ : s.R → Color) :
    ∃ k ∈ rows s labels, ∃ π : PalettePermutation,
      ∀ i : Fin labels.length, ∀ c, (col k c).testBit i.val = true ↔
        ∃ r, r ∈ s.ringNeighbors (labels.get i) ∧ ρ r = π.toFun c := by
  obtain ⟨k,hk,π,hπ⟩ := coverage (tag s labels) ρ (List.finRange s.boundary.length)
  refine ⟨k,hk,π,?_⟩
  intro i c
  rw [hπ,actual_bit]
  constructor
  · rintro ⟨r,_,hr,hi⟩
    exact ⟨r,(tag_bit s labels r i).mp hi,hr⟩
  · rintro ⟨r,hi,hr⟩
    exact ⟨r,mem_finRange r,hr,(tag_bit s labels r i).mpr hi⟩

end Recolor.Orbits
