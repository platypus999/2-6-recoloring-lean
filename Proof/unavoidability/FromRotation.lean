import certificates.planarity.Dense
import certificates.planarity.FaceLength

open Equiv Equiv.Perm FourColor
open Recolor.Separation LeanPool.K5MinorFreeChoosability

namespace Recolor.Triangulate

/-- A connected sphere rotation system gives a simple, loopless hypermap
whose face cycles represent the vertices of the original graph. -/
theorem ofConnectedRotation {V : Type} [Finite V] (H : SimpleGraph V) (M : PlaneMap H)
    (connected : H.Connected) (large : 3 ≤ Nat.card V) :
    ∃ G : Hypermap H.Dart, G.Planar ∧ G.Plain ∧ G.Connected ∧ G.Bridgeless ∧
      SimpleEdges G ∧ (∀ d, G.node (G.node d) ≠ d) ∧
      ∃ f : V → Vertex G, Function.Injective f ∧
        ∀ {u v}, H.Adj u v → Adjacent G (f u) (f v) := by
  classical
  letI := Fintype.ofFinite V
  let : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have nbr (v : V) : ∃ w, H.Adj v w := connected.preconnected.exists_adj_of_nontrivial v
  obtain ⟨v⟩ := connected.nonempty
  obtain ⟨w,e⟩ := nbr v
  let : Nonempty H.Dart := ⟨⟨(v,w),e⟩⟩
  let G := SphereGraph.dualMap M
  have conn : G.Connected := (SphereGraph.components G).symm.trans
    (Nat.le_antisymm (numComponents_le_one_of_connected M.isRotationSystem connected)
      (one_le_numComponents M.rot (dartSymm H)))
  have plain : G.Plain := ⟨SimpleGraph.Dart.symm_involutive,
    fun d q => d.adj.ne (congrArg (fun a : H.Dart => a.snd) q)⟩
  have loopless : G.Bridgeless := fun d h =>
    d.adj.ne (r_eq_of_sameCycle (r := id) (fun z => M.isRotationSystem.fst_apply z) h)
  have simple : SimpleEdges G := fun d e hu hv =>
    SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg (SphereGraph.tails M) hu)
      (congrArg (SphereGraph.tails M) hv))
  refine ⟨G, (SphereGraph.planar_iff G).mpr M.eulerDefect_eq_zero, plain, conn,
    loopless, simple, ?_, (SphereGraph.vertices M nbr).symm,
    (SphereGraph.vertices M nbr).symm.injective, fun h => SphereGraph.vertices_adj M nbr h⟩
  intro d h
  change M.facePerm.symm (M.facePerm.symm d) = d at h
  have eq := congrArg (fun q => M.facePerm (M.facePerm q)) h
  exact SphereGraph.noTwoFace M connected large d (by simpa using eq.symm)

end Recolor.Triangulate
