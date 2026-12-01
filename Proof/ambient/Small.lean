import ambient.Host
import Decomposition
import LowDegree
import ambient.Realization

namespace Recolor.Separation
open FourColor

theorem small_mixing {V : Type} [Finite V] (A : V → V → Prop)
    (irr : ∀ x, ¬ A x x) (small : Nat.card V ≤ 6) : Mixing A := by
  classical
  letI := Fintype.ofFinite V
  let P : Patch V Empty := ⟨A,fun _ _ => False,fun _ _ => False⟩
  let ls (x : V) : List V := (Finset.univ.erase x).toList
  let B : P.FiveBound := {
    vertices := Finset.univ.toList
    covers := by simp
    neighbors := fun x => (ls x).map Sum.inl
    contains := by
      intro x z near
      cases z with
      | inr r => exact r.elim
      | inl y =>
        have ne : y ≠ x := by
          intro eq
          subst y
          exact near.elim (irr _) (irr _)
        exact List.mem_map.mpr ⟨y, by simp [ls,ne], rfl⟩
    degree := by
      intro x
      simpa only [List.length_map,ls,Finset.length_toList,Finset.card_erase_of_mem
        (Finset.mem_univ x),Finset.card_univ,← Nat.card_eq_fintype_card] using
        (show Nat.card V - 1 ≤ 5 by omega)
    loopless := irr }
  intro a b ha hb
  let ρ : Empty → Color := Empty.elim
  have q := B.connect P (ρ := ρ) (a := a) (b := b)
    ⟨ha,fun _ r => r.elim⟩ ⟨hb,fun _ r => r.elim⟩
  exact q.bindSteps id (fun h => .single ⟨h.1.1,h.2.1,h.2.2.1⟩)

def singletonPlacement {V : Type} (u : V) : Placement V Unit {w : V // w ≠ u} where
  inside := fun _ => u
  rim := Subtype.val
  one := fun _ _ _ => Subsingleton.elim _ _
  two := Subtype.val_injective
  disjoint := fun _ r => Ne.symm r.property

theorem low_placement (H : Host) (d : H.D) (low : H.G.arity d ≤ 4) :
    ∃ P : Patch Unit {w : H.V // w ≠ vertex H.G d},
      P.Reducible ∧ (singletonPlacement (vertex H.G d)).Fits P H.adj := by
  classical
  let u := vertex H.G d
  let R := {w : H.V // w ≠ u}
  let B := graph H.G H.spherical.base.base.plain H.loopless
  let T := dartTour H.G H.simple H.spherical.base.base.plain H.spherical.base.base.cubic H.loopless d
  let nb (i : Fin (H.G.arity d)) : R := ⟨T.val i, fun eq => B.irr u (by
    have e := T.edge i i.isLt
    rwa [eq] at e)⟩
  let ns := (List.finRange (H.G.arity d)).map nb
  let edge (r t : R) := H.adj r.val t.val
  have len : ns.length ≤ 4 := by simpa [ns] using low
  refine ⟨vertexPatch ns edge,lowDegree_reducible ns edge len,⟨?_,?_,?_,?_⟩⟩
  · intro _ _ e; exact False.elim (B.irr u e)
  · intro _ r e
    obtain ⟨j,hj,hv⟩ := T.complete r.val e
    exact List.mem_map.mpr ⟨⟨j,hj⟩,Catalog.mem_finRange _,Subtype.ext hv⟩
  · intro _ _ e; exact .inl e
  · intro _ o _
    have hu : o.val ≠ u := Ne.symm (o.2.1 ())
    exact o.2.2 ⟨o.val,hu⟩ rfl

end Recolor.Separation
