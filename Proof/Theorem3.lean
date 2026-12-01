import Reconfiguration
import ambient.Components
import unavoidability.ComponentPlanarity
import unavoidability.PlaneEmbedding
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Recolor
open LeanPool.K5MinorFreeChoosability Separation

private theorem component_result {V : Type} [Finite V] (G : SimpleGraph V)
    (planar : IsPlanar G) (con : G.Connected) : Mixing G.Adj ∧ G.Colorable 6 := by
  classical
  by_cases small : Nat.card V ≤ 2
  · letI := Fintype.ofFinite V
    obtain ⟨f⟩ : Nonempty (V ↪ Fin 6) := Function.Embedding.nonempty_of_card_le (by
      simpa only [←Nat.card_eq_fintype_card,Nat.card_fin] using (show Nat.card V ≤ 6 by omega))
    exact ⟨small_mixing G.Adj (fun _ => G.irrefl) (by omega),
      ⟨SimpleGraph.Coloring.mk f (fun e eq => e.ne (f.injective eq))⟩⟩
  · have embed := Triangulate.embedding_of_isPlanar G planar con (by omega)
    obtain ⟨c⟩ := coloring_of_embedding G embed
    exact ⟨mixing_of_triangulation host_mixing embed (fun _ _ e => e.symm),
      ⟨SimpleGraph.Coloring.mk c.val (fun e => c.property _ _ e)⟩⟩

/-- Theorem 3. For every finite simple planar graph and every k ≥ 2, the
graph of proper six-colorings under changes on at most k vertices is connected.
Planarity is the existence of an ordinary genus-zero rotation system. -/
theorem theorem3 {V : Type} [Finite V] (G : SimpleGraph V) (planar : IsPlanar G)
    (k : Nat) (hk : 2 ≤ k) : (reconfiguration G k).Connected := by
  classical
  have each (C : G.ConnectedComponent) := component_result C.toSimpleGraph
    (Triangulate.planar_component G planar C) C.connected_toSimpleGraph
  have mixing := mixing_of_components G (fun C => (each C).1)
  have six : G.Colorable 6 :=
    SimpleGraph.colorable_iff_forall_connectedComponent.mpr (fun C => (each C).2)
  obtain ⟨c⟩ := six
  letI : Nonempty (Coloring G) := ⟨⟨c,fun _ _ e => c.valid e⟩⟩
  exact ⟨fun a b => reachable_of_vr G k (mixing_vr mixing hk a.property b.property)
    a.property b.property⟩

#print axioms theorem3
end Recolor
