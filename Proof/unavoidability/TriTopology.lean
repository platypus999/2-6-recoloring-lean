import unavoidability.Triangulate
import FourColor.Euler

open FourColor Equiv Equiv.Perm Recolor.Separation
namespace Recolor.Triangulate

variable {D : Type} [Finite D] (G : Hypermap D) (hp : G.Plain)

private abbrev component (t : Tag) (x : D) := Quotient.mk (map G hp).gcompSetoid (t,x)

private theorem sameCopies (t : Tag) (x : D) : component G hp t x = component G hp .a x := by
  let Q := component G hp
  have n (u : TD D) : Quotient.mk (map G hp).gcompSetoid u = Quotient.mk _ (cycle u) :=
    Quotient.sound (.rel _ _ ((map G hp).glink_node u))
  have e (u : TD D) : Quotient.mk (map G hp).gcompSetoid u = Quotient.mk _ (flip G u) :=
    Quotient.sound (.rel _ _ ((map G hp).glink_edge u))
  have ba : Q .b x = Q .a x := (n (.a,x)).symm
  have ca : Q .c x = Q .a x := n (.c,x)
  have fa : Q .f x = Q .a x := (e (.f,x)).trans ba
  have da : Q .d x = Q .a x := (n (.f,x)).symm.trans fa
  have ea : Q .e x = Q .a x := (n (.d,x)).symm.trans da
  have ga : Q .g x = Q .a x := (e (.g,x)).trans ea
  cases t
  · rfl
  · exact ba
  · exact ca
  · exact da
  · exact ea
  · exact fa
  · exact ga
  · exact (n (.g,x)).symm.trans ga
  · exact (n (.i,x)).trans ga

theorem connected (hc : G.Connected) : (map G hp).Connected := by
  have en (x : D) : component G hp .a x = component G hp .a (G.edge x) :=
    Quotient.sound (.rel _ _ ((map G hp).glink_edge (.a,x)))
  have nn (x : D) : component G hp .a x = component G hp .a (G.node x) :=
    (sameCopies G hp .c x).symm.trans ((show component G hp .c x = component G hp .d (G.node x) from
      Quotient.sound (.rel _ _ ((map G hp).glink_edge (.c,x)))).trans (sameCopies G hp .d _))
  have ff (x : D) : component G hp .a x = component G hp .a (G.face x) := by
    have h := (en (G.node (G.face x))).symm.trans (nn (G.face x)).symm
    rwa [G.faceK] at h
  have lift {x y : D} (h : G.gcompSetoid x y) : component G hp .a x = component G hp .a y := by
    change Relation.EqvGen G.GLink x y at h
    induction h with
    | rel a b hab =>
      rcases hab with rfl|rfl|rfl
      · exact en _
      · exact nn _
      · exact ff _
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihn ihm => exact ihn.trans ihm
  obtain ⟨su,⟨q⟩⟩ := Nat.card_eq_one_iff_unique.mp hc
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun p q => ?_⟩,⟨component G hp .a x⟩⟩
  obtain ⟨⟨a,u⟩,rfl⟩ := Quotient.exists_rep p
  obtain ⟨⟨b,v⟩,rfl⟩ := Quotient.exists_rep q
  exact (sameCopies G hp a u).trans ((lift (Quotient.exact (su.elim (Quotient.mk _ u) (Quotient.mk _ v)))).trans
    (sameCopies G hp b v).symm)

theorem spherical (hc : G.Connected) (planar : G.Planar) : (map G hp).PlanarPlainCubicConnected := by
  classical
  letI := Fintype.ofFinite D
  have c := connected G hp hc
  refine ⟨⟨⟨plain G hp,cubic G hp⟩,c⟩,(Hypermap.cubic_Euler (plain G hp) (cubic G hp) c).mpr ?_⟩
  have h := G.evenGenus
  simp only [Hypermap.EvenGenus,Hypermap.EulerLhs,Hypermap.EulerRhs,show G.genus = 0 from planar,
    show G.compCount = 1 from hc] at h
  have ev := hp.card_eq
  have f : cycleCount (map G hp).face = cycleCount G.face + (Nat.card D + cycleCount G.node) := by
    change Nat.card (Vertex (map G hp)) = Nat.card (Vertex G) + (Nat.card D + Nat.card (Face G))
    have hf := Nat.card_congr (vertexEquiv G hp)
    simpa only [index,Nat.card_sum] using hf
  have sz : Nat.card (TD D) = 9 * Nat.card D := by
    rw [show Nat.card (TD D) = Nat.card Tag * Nat.card D from Nat.card_prod _ _]
    congr
    rw [Nat.card_eq_fintype_card]; decide
  omega

end Recolor.Triangulate
