import unavoidability.TriSimple
import unavoidability.TriTopology
import unavoidability.FromRotation
import ambient.Induction

namespace Recolor.Triangulate
open LeanPool.K5MinorFreeChoosability Separation FourColor

/-- Every connected plane graph on at least three vertices embeds injectively
    as a subgraph in a simple triangulation of the sphere. The added vertices
    are the old darts and the old faces. The face expansion works at bridges
    and at repeated occurrences of a cut vertex on the same facial walk. -/
theorem embedding_of_isPlanar {V : Type} [Finite V] (H : SimpleGraph V) (planar : IsPlanar H)
    (con : H.Connected) (large : 3 ≤ Nat.card V) : HasTriangulatedEmbedding H.Adj := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨M⟩ := planar
  obtain ⟨G,hplan,hp,hcon,nl,sim,long,f,inj,adj⟩ := ofConnectedRotation H M con large
  let T : Host := ⟨TD H.Dart,inferInstance,map G hp,spherical G hp hcon hplan,noLoops G hp nl,
    simple G hp nl sim long⟩
  exact ⟨T,old G hp ∘ f,(old_injective G hp).comp inj,fun _ _ e => old_adjacent G hp (adj e)⟩

#print axioms embedding_of_isPlanar
end Recolor.Triangulate
