import reducibility.Peel
import certificates.Buffers

namespace Recolor.Peel
variable {S Y R : Type} [DecidableEq S] [DecidableEq Y] [DecidableEq R]
variable (P : Patch (S ⊕ Y) R) (B : Fiber.Board (fiber P))
  (M : (S ⊕ Y) → (S ⊕ Y) → Bool) (N : Y → Y → Bool)

def crossMark (x : S) : Y ⊕ R → Bool
  | .inl y => M (.inl x) (.inr y)
  | .inr _ => false

theorem lifts_of_boards (lowSingle : ∀ y, B.singleCheck (crossMark M) (.inl y) = true)
    (allow : ∀ y z, N y z = true → M (.inr y) (.inr z) = true ∧ B.swapCheck (.inl y) (.inl z) = true) :
    Lifts P (fun i j => M i j = true) (fun i j => N i j = true) := by
  intro ρ e f mv
  cases mv with
  | one y ch same =>
    have change : (join e ρ) (.inl y) ≠ (join f ρ) (.inl y) := ch
    have support : ∀ z, z ≠ Sum.inl y → (join f ρ) z = (join e ρ) z := by
      intro z hz
      cases z with
      | inr _ => rfl
      | inl t => exact same t (fun eq => hz (eq ▸ rfl))
    obtain common | ⟨s, r, a, b, ar, _, rr, ax, bx, others, ga, gb⟩ :=
      B.single_sound (crossMark M) (lowSingle y) (join e ρ) (join f ρ) change support
    · obtain ⟨a, ga, gb⟩ := common
      exact ⟨a,a,ga,gb, moveRight (fun y z h => (allow y z h).1) a (.one y ch same)⟩
    · have ry : r = .inl y := by
        apply Classical.byContradiction
        intro ne
        exact rr (support r ne).symm
      subst r
      refine ⟨a,b,ga,gb, .swap (.inl s) (.inr y) ar (by
        change a s ≠ e y; exact ax ▸ Ne.symm ch) bx ax.symm ?_⟩
      intro v hx hy
      cases v with
      | inl x => exact others x (fun he => hx (he ▸ rfl))
      | inr z => exact same z (fun he => hy (he ▸ rfl))
  | swap y z ed ch l r same =>
    have support : ∀ v, v ≠ Sum.inl y → v ≠ Sum.inl z → (join f ρ) v = (join e ρ) v := by
      intro v hy hz
      cases v with
      | inr _ => rfl
      | inl t => exact same t (fun eq => hy (eq ▸ rfl)) (fun eq => hz (eq ▸ rfl))
    obtain ⟨a, ga, gb⟩ := B.swap_sound (allow y z ed).2 (join e ρ) (join f ρ) l r support
    exact ⟨a,a,ga,gb,moveRight (fun u v h => (allow u v h).1) a (.swap y z ed ch l r same)⟩
end Recolor.Peel
