import LeanPool.K5MinorFreeChoosability.Planar.MinorClosed

namespace Recolor.Triangulate
open LeanPool.K5MinorFreeChoosability
variable {V : Type} [Finite V] (H : SimpleGraph V)

/-- An induced component inherits the plane embedding by minor closure. -/
theorem planar_component (planar : IsPlanar H) (C : H.ConnectedComponent) : IsPlanar C.toSimpleGraph := by
  classical
  apply planar.of_isMinor
  refine ⟨⟨fun v => {v.val},fun _ => Finset.singleton_nonempty _,?_,?_,?_⟩⟩
  · intro v
    rw [← connSet_iff_induce_connected]
    simpa using connSet_singleton H v.val
  · intro u v ne
    simpa using fun h => ne (Subtype.ext h)
  · intro u v edge
    exact ⟨u.val,by simp,v.val,by simp,edge⟩

end Recolor.Triangulate
