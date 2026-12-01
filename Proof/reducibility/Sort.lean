import Std

namespace Recolor.Reflect
variable {α : Type} (le : α → α → Bool)

/-- Length-fueled merge and merge sort reduce by the kernel's ordinary Nat
recursor. Even at zero fuel the result is always a permutation of the input. -/
def merge : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if le x y then x :: merge n xs (y::ys) else y :: merge n (x::xs) ys

theorem merge_perm (n : Nat) (xs ys : List α) : (merge le n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        simp only [merge]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

def sortAux : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, x::y::ys =>
    let all := x::y::ys
    let l := all.length
    merge le l (sortAux n (all.take (l/2))) (sortAux n (all.drop (l/2)))

theorem sortAux_perm (n : Nat) (xs : List α) : (sortAux le n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact .refl _
  | succ n ih =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      cases xs with
      | nil => exact .refl _
      | cons y ys =>
        let all := x::y::ys
        let half := all.length/2
        have h := (merge_perm le all.length (sortAux le n (all.take half)) (sortAux le n (all.drop half))).trans
          ((ih (all.take half)).append (ih (all.drop half)))
        change (merge le all.length (sortAux le n (all.take half)) (sortAux le n (all.drop half))).Perm all
        simpa only [List.take_append_drop] using h

def sort (xs : List α) : List α := sortAux le (xs.length.log2 + 1) xs
theorem sort_perm (xs : List α) : (sort le xs).Perm xs := sortAux_perm _ _ _
end Recolor.Reflect
