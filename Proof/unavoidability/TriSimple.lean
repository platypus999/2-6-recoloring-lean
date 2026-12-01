import unavoidability.Triangulate

open FourColor Equiv Equiv.Perm
namespace Recolor.Triangulate
open Separation Tag
variable {D : Type} [Finite D] (G : Hypermap D) (hp : G.Plain)

private theorem inverseQ (d : D) : vertex G ((Equiv.symm G.node) d) = vertex G (G.edge d) := by
  have e : (Equiv.symm G.node) d = G.face (G.edge d) := G.node.injective (by simp)
  rw [e]; exact Quotient.sound (G.cface_face _).symm

private theorem faceQ (d : D) : (Quotient.mk (SameCycle.setoid G.node) (G.node d)) = Quotient.mk _ d :=
  Quotient.sound (G.cnode_node d).symm

private theorem old_ne (nl : G.Bridgeless) (d : D) : vertex G d ≠ vertex G (G.edge d) :=
  fun h => nl d (Quotient.exact h)

private theorem noFacialFixed (nl : G.Bridgeless) (d : D) : (Equiv.symm G.node) d ≠ d := by
  intro h; exact old_ne G nl d ((congrArg (vertex G) h).symm.trans (inverseQ G d))

private theorem across (nl : G.Bridgeless) (x : D) :
    vertex G (G.edge ((Equiv.symm G.node) x)) ≠ vertex G (G.edge x) :=
  fun eq => old_ne G nl _ ((inverseQ G x).trans eq.symm)

theorem noLoops (nl : G.Bridgeless) : (map G hp).Bridgeless := by
  rintro ⟨t,x⟩ e
  have h := congrArg (code G hp) (Quotient.sound e)
  change name G (t,x) = name G (flip G (t,x)) at h
  cases t <;> simp [name,flip,hp.edge_edge,inverseQ,faceQ] at h
  all_goals first | exact old_ne G nl _ h | exact old_ne G nl _ h.symm | exact noFacialFixed G nl _ h | exact noFacialFixed G nl _ h.symm

private theorem inv2 (long : ∀ d, G.node (G.node d) ≠ d) (a b : D)
    (h : (Equiv.symm G.node) a = b) (h' : a = (Equiv.symm G.node) b) : False := by
  have p := congrArg G.node h
  have q := congrArg G.node h'
  simp only [Equiv.apply_symm_apply] at p q
  exact long a (by rw [q,←p])

/-- All directed edges have distinct endpoint pairs. Original edges remain
    unique, and the collar around each original face has length at least three. -/
theorem simple (nl : G.Bridgeless) (simpOld : SimpleEdges G) (long : ∀ d, G.node (G.node d) ≠ d) :
    SimpleEdges (map G hp) := by
  rintro ⟨t,x⟩ ⟨s,y⟩ q r
  have a := congrArg (code G hp) q
  have b := congrArg (code G hp) r
  change name G (t,x) = name G (s,y) at a
  change name G (flip G (t,x)) = name G (flip G (s,y)) at b
  cases t <;> cases s <;> simp [name,flip,hp.edge_edge,inverseQ,faceQ] at a b ⊢
  all_goals first
    | assumption
    | exact simpOld x y b a
    | exact False.elim (inv2 G long _ _ a b)
    | exact False.elim (inv2 G long _ _ b a)
    | exact False.elim (inv2 G long _ _ a.symm b.symm)
    | exact False.elim (inv2 G long _ _ b.symm a.symm)
    | subst_vars; first | exact old_ne G nl _ a | exact old_ne G nl _ b | exact old_ne G nl _ a.symm | exact old_ne G nl _ b.symm | exact across G nl _ b | exact across G nl _ b.symm

theorem old_injective : Function.Injective (old G hp) := by
  intro x y e
  have f (p : Vertex G) : code G hp (old G hp p) = Sum.inl p := Quotient.inductionOn p fun _ => rfl
  have h := congrArg (code G hp) e
  rw [f,f] at h; exact Sum.inl.inj h

theorem old_adjacent {x y : Vertex G} (e : Adjacent G x y) :
    Adjacent (map G hp) (old G hp x) (old G hp y) := by
  obtain ⟨d,rfl,rfl⟩ := e
  apply adjacent_symm _ (plain G hp)
  refine ⟨(.a,d),?_,?_⟩
  · apply (vertexEquiv G hp).injective; rfl
  · apply (vertexEquiv G hp).injective
    change name G (.a,G.edge d) = .inl (vertex G d)
    simp [name,hp.edge_edge]

end Recolor.Triangulate
