import FourColor.Birkhoff

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation
variable {D : Type*} (G : Hypermap D)

abbrev Vertex := Quotient (SameCycle.setoid G.face)
abbrev vertex (x : D) : Vertex G := Quotient.mk _ x

def Adjacent (u v : Vertex G) : Prop :=
  ∃ x : D, vertex G x = u ∧ vertex G (G.edge x) = v

theorem adjacent_iff {x y : D} : Adjacent G (vertex G x) (vertex G y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨e,he,he'⟩; exact ⟨e,(Quotient.exact he).symm,Quotient.exact he'⟩
  · rintro ⟨e,he,he'⟩; exact ⟨e,Quotient.sound he.symm,Quotient.sound he'⟩

theorem adjacent_symm (hp : G.Plain) {x y : Vertex G} (h : Adjacent G x y) : Adjacent G y x := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨G.edge e, rfl, by rw [hp.edge_edge]⟩

theorem adjacent_irr (hb : G.Bridgeless) (x : Vertex G) : ¬ Adjacent G x x := by
  rintro ⟨e,h1,h2⟩
  exact hb e (Quotient.exact (h1.trans h2.symm))

end Recolor.Separation
