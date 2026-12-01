import ambient.Realization
import unavoidability.MarkedPositive

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation
open Discharging Discharging.Degree
set_option maxHeartbeats 2500000

/-- Lemma 22 for a finite simple triangulation of the sphere, represented
by its dual plain cubic hypermap. Simplicity excludes loops and parallel
primal edges. The conclusion spells out the injective, induced and facial
embedding and the complete neighborhoods of the inner vertices. -/
theorem lemma22 {D : Type} [Finite D] (G : Hypermap D) (hG : G.PlanarPlainCubicConnected)
    (nl : G.Bridgeless) (simple : SimpleEdges G) (minDegree : ∀ d, 5 ≤ G.arity d) :
    ∃ s ∈ catalog, AppearsStrongly G s := by
  classical
  obtain ⟨L⟩ := Choice.exists_choice (family G hG nl)
  cases L with
  | whole good =>
    let L : Choice (family G hG nl) := .whole good
    obtain ⟨d, hd⟩ := sphere_appears G hG minDegree
    apply strong_at_match G hG nl simple minDegree L d (by trivial)
    have eq : assignment G L = (degreeClass ∘ G.arity) := by
      funext x
      simp [assignment,L,Choice.inside]
    rw [eq]
    exact hd
  | disk C realized bad smallest =>
    let L : Choice (family G hG nl) := .disk C realized bad smallest
    obtain ⟨d, inner, hd⟩ := marked_cut_match G hG simple nl minDegree C bad realized
    apply strong_at_match G hG nl simple minDegree L d inner
    have eq : degreeRim G (assignment G L) d = degreeRim G
        (fun x => if vertex G x ∈ C.ring then eightPlus else degreeClass (G.arity x)) d := by
      apply List.map_congr_left
      intro z hz
      have vz : vertex G z = vertex G d := Quotient.sound ((mem_orbitList.mp hz).symm)
      have neighbor : Adjacent G (vertex G d) (vertex G (G.edge z)) := ⟨z,vz,rfl⟩
      have closed := C.closure_of_neighbor inner (.inr neighbor)
      rcases closed with i | r
      · have off := (C.parts _).mp (.inl i)
        simp [assignment, L, Choice.inside, i, off]
      · have outside : vertex G (G.edge z) ∉ C.inner := fun h => (C.parts _).mp (.inl h) r
        simp [assignment, L, Choice.inside, r, outside]
    rwa [eq]

#print axioms lemma22
end Recolor.Separation
