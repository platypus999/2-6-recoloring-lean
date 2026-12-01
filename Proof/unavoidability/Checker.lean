import unavoidability.Spec

namespace Recolor.Discharging
open Degree

/-- Upper bound on the net gain along an edge whose two flanking degrees are unknown. -/
def upperGain : Degree → Degree → Int
  | five, five => 0
  | five, six | five, seven => -2
  | five, eightPlus => -4
  | six, five => 2
  | six, six => 0
  | six, seven | six, eightPlus => -2
  | seven, five => 4
  | eightPlus, five => 6
  | _, six => 2
  | _, _ => 0

def upperAny : Degree → Int
  | five => 0 | six => 2 | seven => 4 | eightPlus => 6

theorem gain_le_upper (c x a b : Degree) : gain c x a b ≤ upperGain c x := by
  cases c <;> cases x <;> cases a <;> cases b <;> decide

theorem upper_le_any (c x : Degree) : upperGain c x ≤ upperAny c := by
  cases c <;> cases x <;> decide

def sumUpper (c : Degree) : List Degree → Int
  | [] => 0
  | x :: xs => upperGain c x + sumUpper c xs

theorem sumGains_le (c i : Nat) (ring xs : List Degree) :
    sumGains c ring i xs ≤ sumUpper (degreeClass c) xs := by
  induction xs generalizing i with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (gain_le_upper ..) (ih (i+1))

theorem sumUpper_append (c : Degree) (p s : List Degree) :
    sumUpper c (p ++ s) = sumUpper c p + sumUpper c s := by
  induction p with
  | nil => simp [sumUpper]
  | cons x p ih => simp [sumUpper, ih, Int.add_assoc]

theorem sumUpper_length (c : Degree) (s : List Degree) :
    sumUpper c s ≤ (s.length : Int) * upperAny c := by
  induction s with
  | nil => simp [sumUpper]
  | cons x xs ih =>
    have hx := upper_le_any c x
    simp only [sumUpper, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

def estimate (c : Nat) (p : List Degree) (n : Nat) : Int :=
  14 * (6 - (c : Int)) + sumUpper (degreeClass c) p + (n : Int) * upperAny (degreeClass c)

theorem charge_le_estimate (c : Nat) (p s : List Degree) :
    finalCharge c (p ++ s) ≤ estimate c p s.length := by
  have h := sumGains_le c 0 (p ++ s) (p ++ s)
  rw [sumUpper_append] at h
  have h' := sumUpper_length (degreeClass c) s
  unfold finalCharge estimate
  omega

/-- The search prunes a prefix only if the checked numerical bound is nonpositive.
    At complete words it computes the exact charge and performs the literal catalogue test. -/
def verify (c : Nat) (p : List Degree) : Nat → Bool
  | 0 => decide (finalCharge c p ≤ 0) || appears c p
  | n+1 =>
    decide (estimate c p (n+1) ≤ 0) ||
      (verify c (p ++ [five]) n && verify c (p ++ [six]) n &&
       verify c (p ++ [seven]) n && verify c (p ++ [eightPlus]) n)

theorem verify_sound (c : Nat) (p s : List Degree) (h : verify c p s.length = true)
    (pos : 0 < finalCharge c (p ++ s)) : appears c (p ++ s) = true := by
  induction s generalizing p with
  | nil =>
    simp only [List.append_nil] at pos ⊢
    simpa [verify, Int.not_le.mpr pos] using h
  | cons x xs ih =>
    have hb := charge_le_estimate c p (x :: xs)
    have he : ¬ estimate c p (xs.length+1) ≤ 0 := by simpa using (show ¬ estimate c p (x :: xs).length ≤ 0 by omega)
    simp only [List.length_cons, verify, he, decide_false, Bool.false_or, Bool.and_eq_true] at h
    have hh : verify c (p ++ [x]) xs.length = true := by
      cases x with
      | five => exact h.1.1.1
      | six => exact h.1.1.2
      | seven => exact h.1.2
      | eightPlus => exact h.2
    simpa using ih (p ++ [x]) hh (by simpa using pos)

end Recolor.Discharging
