import reducibility.Semantics

namespace Recolor

/-- A change of color names with an explicit inverse. -/
structure PalettePermutation where
  toFun : Color → Color
  invFun : Color → Color
  leftInv : ∀ c, invFun (toFun c) = c
  rightInv : ∀ c, toFun (invFun c) = c

namespace PalettePermutation
theorem injective (π : PalettePermutation) {i j} (h : π.toFun i = π.toFun j) : i = j := by
  simpa only [π.leftInv] using congrArg π.invFun h
end PalettePermutation

namespace Patch
variable {X R : Type} (P : Patch X R)

def Forbidden (ρ : R → Color) (x : X) (c : Color) : Prop :=
  ∃ r, P.cross x r ∧ ρ r = c

/-- The signature of σ is at least as restrictive as that of ρ after renaming.
Equal signatures in Algorithm 1 supply this condition in both directions. -/
def Dominates (σ ρ : R → Color) (π : PalettePermutation) : Prop :=
  ∀ x c, P.Forbidden ρ x (π.toFun c) → P.Forbidden σ x c

def ReverseRooted (ρ : R → Color) : Prop :=
  ∃ root, P.Phi ρ root ∧ ∀ a, Path (P.ReverseStep ρ) root a

theorem phi_of_dominates {σ ρ : R → Color} {π : PalettePermutation}
    (dom : P.Dominates σ ρ π) {a} (ha : P.Phi σ a) : P.Phi ρ (π.toFun ∘ a) := by
  refine ⟨fun x y e h => ha.1 x y e (π.injective h), ?_⟩
  intro x r e h
  obtain ⟨s, hs, hcol⟩ := dom x (a x) ⟨r, e, h.symm⟩
  exact ha.2 x s hs hcol.symm

theorem clean_of_dominates {σ ρ : R → Color} {π : PalettePermutation}
    (dom : P.Dominates σ ρ π) {a x} (h : P.Clean σ a x) : P.Clean ρ (π.toFun ∘ a) x := by
  refine ⟨fun y e he => h.1 y e (π.injective he),
          fun y e he => h.2.1 y e (π.injective he), ?_⟩
  intro r e he
  obtain ⟨s, hs, hcol⟩ := dom x (a x) ⟨r, e, he.symm⟩
  exact h.2.2 s hs hcol.symm

theorem reverseStep_of_dominates {σ ρ : R → Color} {π : PalettePermutation}
    (dom : P.Dominates σ ρ π) {a b} (h : P.ReverseStep σ a b) :
    P.ReverseStep ρ (π.toFun ∘ a) (π.toFun ∘ b) :=
  ⟨h.1.mapColors _ π.injective, fun x ch =>
    P.clean_of_dominates dom (h.2 x (fun eq => ch (congrArg π.toFun eq)))⟩

theorem reverseRooted_of_dominates {σ ρ : R → Color} {π : PalettePermutation}
    (dom : P.Dominates σ ρ π) (h : P.ReverseRooted σ) : P.ReverseRooted ρ := by
  obtain ⟨root, good, paths⟩ := h
  refine ⟨π.toFun ∘ root, P.phi_of_dominates dom good, ?_⟩
  intro a
  have p := (paths (π.invFun ∘ a)).map (fun b => π.toFun ∘ b) (P.reverseStep_of_dominates dom)
  simpa only [Function.comp_def, π.rightInv] using p

theorem ReverseRooted.rooted {ρ : R → Color} (h : P.ReverseRooted ρ) : P.Rooted ρ := by
  obtain ⟨root, good, paths⟩ := h
  exact P.rooted_of_reverseReach good paths
end Patch
end Recolor
