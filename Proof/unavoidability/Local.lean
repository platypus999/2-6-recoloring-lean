import unavoidability.C5
import unavoidability.C6
import unavoidability.C7
import unavoidability.C8
import unavoidability.C9
import unavoidability.C10

namespace Recolor.Discharging
open Degree

theorem localCheck (c : Nat) (d : List Degree) (lo : 5 ≤ c) (hi : c ≤ 10)
    (len : d.length = c) (pos : 0 < finalCharge c d) : appears c d = true := by
  have hc : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
  have hv : verify c [] c = true := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact verify_degree_5
    · exact verify_degree_6
    · exact verify_degree_7
    · exact verify_degree_8
    · exact verify_degree_9
    · exact verify_degree_10
  exact verify_sound c [] d (len ▸ hv) pos

/-- The degree at index `i` of an oriented rim, starting at `s`. -/
def orientedDegree (c : Nat) (d : List Degree) (s : Nat) (rev : Bool) (i : Nat) : Degree :=
  d[(s + (if rev then c - i else i)) % c]?.getD five

/-- The local, exhaustive unavoidability statement of Lemma 21, including the
    condition at an isolated blank. The quantified ring can have any ordering. -/
theorem lemma21 (c : Nat) (d : List Degree) (lo : 5 ≤ c) (hi : c ≤ 10)
    (len : d.length = c) (pos : 0 < finalCharge c d) :
    ∃ word, (c, word) ∈ catalog ∧ ∃ s < c, ∃ rev : Bool, ∀ i < c,
      (entry word i ≠ 0 → orientedDegree c d s rev i = degreeClass (entry word i)) ∧
      (entry word i = 0 → entry word ((i + c - 1) % c) ≠ 0 →
        entry word ((i+1) % c) ≠ 0 → orientedDegree c d s rev i ≠ five) := by
  have h := localCheck c d lo hi len pos
  unfold appears at h
  obtain ⟨⟨k, w⟩, hw, hp⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range,
    Bool.or_eq_true] at hp
  obtain ⟨rfl, s, hs, hs'⟩ := hp
  have ha : ∃ rev, aligned k w d s rev = true := by
    rcases hs' with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨rev, hr⟩ := ha
  refine ⟨w, hw, s, hs, rev, ?_⟩
  intro i hi
  have ht := List.all_eq_true.mp hr i (List.mem_range.mpr hi)
  change fitsEntry k w i (orientedDegree k d s rev i) = true at ht
  constructor
  · intro e
    simpa [fitsEntry, e] using ht
  · intro e a b
    simpa [fitsEntry, e, a, b] using ht

/-- Degrees at least 11 always have strictly negative final charge. -/
theorem largeCenter (c : Nat) (d : List Degree) (len : d.length = c) (hc : 11 ≤ c) :
    finalCharge c d < 0 := by
  have h := charge_le_estimate c [] d
  have he : degreeClass c = eightPlus := by
    simp [degreeClass, show ¬ c ≤ 5 by omega, show c ≠ 6 by omega, show c ≠ 7 by omega]
  simp [estimate, he, sumUpper, upperAny, len] at h
  omega

end Recolor.Discharging
