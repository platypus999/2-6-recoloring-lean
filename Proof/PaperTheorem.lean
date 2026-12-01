import Theorem3
import independent.SemanticChecks

/-! Direct formulation on mathlib colorings, with the number of differing
vertices as the adjacency bound. The graph vertex type can live in any universe. -/
namespace Recolor.Paper
open LeanPool.K5MinorFreeChoosability

def coloringGraph {V : Type*} (G : SimpleGraph V) (k : Nat) : SimpleGraph (G.Coloring (Fin 6)) where
  Adj := fun a b => a ≠ b ∧ Nat.card {v // a v ≠ b v} ≤ k
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun v => ne_comm (a := b v) (b := a v)))]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def coloringGraphIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : Nat) : coloringGraph G k ≃g coloringGraph H k := by
  let e := SimpleGraph.coloringCongr f (Equiv.refl (Fin 6))
  refine {toEquiv := e, map_rel_iff' := ?_}
  intro a b
  have point (c : G.Coloring (Fin 6)) (v : V) : (e c) (f v) = c v := by
    change c (f.symm (f v)) = c v
    rw [f.symm_apply_apply]
  have h : Nat.card {w // (e a) w ≠ (e b) w} = Nat.card {v // a v ≠ b v} := by
    apply Eq.symm
    apply Nat.card_congr (f.toEquiv.subtypeEquiv _)
    intro v
    change _ ↔ (e a) (f v) ≠ (e b) (f v)
    rw [point,point]
  change (e a ≠ e b ∧ _ ≤ k) ↔ (a ≠ b ∧ _ ≤ k)
  rw [h]
  exact and_congr_left (fun _ => not_congr e.injective.eq_iff)

def standardIso {V : Type} [Finite V] (G : SimpleGraph V) (k : Nat) :
    reconfiguration G k ≃g coloringGraph G k := by
  let e := Independent.mathlibColorings G
  refine {toEquiv := e, map_rel_iff' := ?_}
  intro a b
  rw [Independent.exact_reconfiguration_edges]
  change (e a ≠ e b ∧ _ ≤ k) ↔ (a ≠ b ∧ _ ≤ k)
  exact and_congr_left (fun _ => not_congr e.injective.eq_iff)

/-- Theorem 3 directly on mathlib's six-colorings, for a vertex type in any universe. -/
theorem theorem3 {V : Type*} [Finite V] (G : SimpleGraph V) (planar : IsPlanar G)
    (k : Nat) (hk : 2 ≤ k) : (coloringGraph G k).Connected := by
  classical
  letI := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let H := G.map e
  let f : G ≃g H := SimpleGraph.Iso.map e G
  have hH : IsPlanar H := isPlanar_of_iso planar f.symm
  exact (coloringGraphIso f k).connected_iff.mpr
    ((standardIso H k).connected_iff.mp (Recolor.theorem3 H hH k hk))

#print axioms theorem3
end Recolor.Paper
