import ambient.Induction
import certificates.planarity.Smaller
import reducibility.Lemma18

namespace Recolor
open Separation

theorem contracts : Contracts := by
  intro H large u v uv common
  obtain ⟨K,e,lt,maps⟩ := SphereGraph.smaller H (by omega) uv common
  exact ⟨K,lt,e,e.injective,fun _ _ h => maps h⟩

theorem host_mixing (H : Host) : SubgraphMixing H.adj :=
  host_induction contracts Catalog.lemma18 H

/-- Six-color mixing for every finite graph supplied with a triangulated
embedding in the sphere. Additional host vertices and edges are allowed. -/
theorem theorem3_of_triangulated_embedding {V : Type} (G : SimpleGraph V)
    (planar : HasTriangulatedEmbedding G.Adj) (k : Nat) (hk : 2 ≤ k)
    (start finish : V → Color) (hs : Proper G.Adj start) (hf : Proper G.Adj finish) :
    Path (VR G.Adj k) start finish := by
  exact mixing_vr (mixing_of_triangulation host_mixing planar (fun _ _ e => e.symm)) hk hs hf

#print axioms theorem3_of_triangulated_embedding
end Recolor
