import Reconfiguration
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

open Recolor Recolor.Separation FourColor Equiv Equiv.Perm
namespace Recolor.Independent

/-- Recover Mathlib's ordinary graph colorings, assigning one of exactly six
colors to every vertex and distinct colors to adjacent vertices. -/
def mathlibColorings {V : Type} (G : SimpleGraph V) : Coloring G ≃ G.Coloring (Fin 6) where
  toFun c := SimpleGraph.Coloring.mk c.val (fun h => c.property _ _ h)
  invFun c := ⟨c,fun _ _ h => c.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- List witnesses implement the exact support-size cutoff in the submission. -/
theorem size_of_support {V : Type} [Finite V] (k : Nat) (a b : V → Color) :
    Within k a b ↔ Nat.card {v // a v ≠ b v} ≤ k := by
  classical
  letI := Fintype.ofFinite V
  let supp := Finset.univ.filter fun x => a x ≠ b x
  have count : Nat.card {v // a v ≠ b v} = supp.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [count]
  constructor
  · rintro ⟨ls,len,cover⟩
    have sub : supp ⊆ ls.toFinset := by
      intro v hv
      apply List.mem_toFinset.mpr
      by_contra hn
      exact (Finset.mem_filter.mp hv).2 (cover v hn).symm
    exact (Finset.card_le_card sub).trans (ls.toFinset_card_le.trans len)
  · intro h
    refine ⟨supp.toList,by simpa using h,?_⟩
    intro v hv
    by_contra e
    have mem : v ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm e⟩
    exact hv (Finset.mem_toList.mpr mem)

theorem exact_reconfiguration_edges {V : Type} [Finite V] (G : SimpleGraph V) (k : Nat)
    (a b : Coloring G) :
    (reconfiguration G k).Adj a b ↔ a ≠ b ∧ Nat.card {v // a.val v ≠ b.val v} ≤ k :=
  and_congr_right fun _ => size_of_support k a.val b.val

/-- A side touches the face orbit when one of the darts belonging to that
orbit has precisely the required unordered pair as endpoints. -/
def touches {D : Type} (G : Hypermap D) (f : Quotient (SameCycle.setoid G.node))
    (u v : Vertex G) : Prop := ∃ d : D, Quotient.mk _ d = f ∧
    ((vertex G d = u ∧ vertex G (G.edge d) = v) ∨ (vertex G d = v ∧ vertex G (G.edge d) = u))

theorem touches_symm {D : Type} {G : Hypermap D} {f u v} :
    touches G f u v → touches G f v u := fun ⟨d,eq,h⟩ => ⟨d,eq,h.symm⟩

theorem oriented_face {D : Type} [Finite D] (G : Hypermap D) (hp : G.Plain) (hc : G.Cubic)
    (simple : SimpleEdges G) {u v w : Vertex G} (uv : Adjacent G u v) (tw : turn G u v = w) :
    ∃ f, touches G f u v ∧ touches G f v w ∧ touches G f w u := by
  obtain ⟨d,rfl,rfl⟩ := uv
  rw [turn_dart G simple] at tw
  change vertex G (G.edge (G.edge (G.node (G.edge d)))) = w at tw
  rw [hp.edge_edge] at tw
  let z := G.edge d
  let f := Quotient.mk (SameCycle.setoid G.node) z
  have n1 : Quotient.mk (SameCycle.setoid G.node) (G.node z) = f := Quotient.sound (G.cnode_node z).symm
  have n2 : Quotient.mk (SameCycle.setoid G.node) (G.node (G.node z)) = f :=
    (Quotient.sound (G.cnode_node (G.node z)).symm).trans n1
  have t1 : vertex G (G.edge (G.node z)) = vertex G z := Quotient.sound (G.cface_edge_node z)
  have t2 : vertex G (G.edge (G.node (G.node z))) = vertex G (G.node z) :=
    Quotient.sound (G.cface_edge_node _)
  have t3 : vertex G (G.node (G.node z)) = vertex G d := by
    have he := (G.cface_edge_node (G.node (G.node z))).symm
    rw [hc.node_node_node,show G.edge z = d from hp.edge_edge d] at he
    exact Quotient.sound he
  exact ⟨f,⟨z,rfl,.inr ⟨rfl,congrArg (vertex G) (hp.edge_edge d)⟩⟩,
    ⟨G.node z,n1,.inr ⟨tw,t1⟩⟩,
    ⟨G.node (G.node z),n2,.inr ⟨t3,t2.trans tw⟩⟩⟩

/-- Each triangular triple in a strong appearance has a single target face
incident to all three image edges, precisely as in Definition 14. -/
theorem actual_face_orbit {D : Type} [Finite D] (G : Hypermap D) (hp : G.Plain) (hc : G.Cubic)
    (simple : SimpleEdges G) {u v w : Vertex G} (h : ActualFace G u v w) :
    ∃ f, touches G f u v ∧ touches G f v w ∧ touches G f w u := by
  rcases h with ⟨e,t|t⟩
  · exact oriented_face G hp hc simple e t
  · obtain ⟨f,a,b,c⟩ := oriented_face G hp hc simple (adjacent_symm G hp e) t
    exact ⟨f,touches_symm a,touches_symm c,touches_symm b⟩

#print axioms exact_reconfiguration_edges
#print axioms actual_face_orbit
end Recolor.Independent
