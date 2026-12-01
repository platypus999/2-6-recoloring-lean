import unavoidability.Primal
import Tours

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation

variable {D : Type} (G : Hypermap D)

/-- A directed edge of a simple primal graph is determined by its endpoints. -/
def SimpleEdges : Prop := ∀ d e : D, vertex G d = vertex G e →
  vertex G (G.edge d) = vertex G (G.edge e) → d = e

def graph (plain : G.Plain) (noLoops : G.Bridgeless) : Promotion.Graph (Vertex G) where
  adj := Adjacent G
  sym := adjacent_symm G plain
  irr := adjacent_irr G noLoops

noncomputable def degree [Finite D] : Vertex G → Nat :=
  Quotient.lift G.arity (fun _ _ h => G.arity_cface h)

def triangleStep (d : D) := G.edge (G.node (G.edge d))

theorem triangleStep_tail (d : D) : vertex G (triangleStep G d) = vertex G (G.edge d) := by
  apply Quotient.sound
  exact G.cface_edge_node (G.edge d)

theorem triangleStep_cube (hp : G.Plain) (hc : G.Cubic) (d : D) :
    triangleStep G (triangleStep G (triangleStep G d)) = d := by
  simp only [triangleStep, hp.edge_edge, hc.node_node_node]

noncomputable def turn (u v : Vertex G) : Vertex G := by
  classical
  exact if e : Adjacent G u v then vertex G (G.edge (triangleStep G e.choose)) else u

theorem turn_dart (simple : SimpleEdges G) (d : D) :
    turn G (vertex G d) (vertex G (G.edge d)) = vertex G (G.edge (triangleStep G d)) := by
  classical
  have e : Adjacent G (vertex G d) (vertex G (G.edge d)) := ⟨d,rfl,rfl⟩
  rw [turn, dif_pos e, simple e.choose d e.choose_spec.1 e.choose_spec.2]

theorem turn_orbit (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic) (d : D) :
    turn G (vertex G d) (vertex G (G.edge d)) = vertex G (G.edge (G.face d)) := by
  rw [turn_dart G simple, triangleStep, hp.edge_edge]
  apply Quotient.sound
  have eq := hc.node_node (G.face d)
  rw [hp.node_face] at eq
  exact eq ▸ (G.cface_face (G.edge (G.face d))).symm

theorem triangleRules (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic)
    {u v : Vertex G} (uv : Adjacent G u v) :
    Adjacent G v (turn G u v) ∧ turn G v (turn G u v) = u ∧ turn G (turn G u v) u = v := by
  obtain ⟨d,rfl,rfl⟩ := uv
  let e := triangleStep G d
  let k := triangleStep G e
  have cycle : triangleStep G k = d := triangleStep_cube G hp hc d
  have e1 : vertex G e = vertex G (G.edge d) := triangleStep_tail G d
  have e2 : vertex G k = vertex G (G.edge e) := triangleStep_tail G e
  have e3 : vertex G d = vertex G (G.edge k) := cycle ▸ triangleStep_tail G k
  rw [turn_dart G simple d]
  change Adjacent G _ (vertex G (G.edge e)) ∧
    turn G _ (vertex G (G.edge e)) = _ ∧ turn G (vertex G (G.edge e)) _ = _
  refine ⟨⟨e,e1,rfl⟩, ?_, ?_⟩
  · exact e1 ▸ (turn_dart G simple e).trans e3.symm
  · rw [← e2, e3, turn_dart G simple, cycle]

theorem vertex_pow (d : D) (i : Nat) : vertex G ((G.face ^ i) d) = vertex G d := by
  apply Quotient.sound
  exact (show G.CFace d ((G.face ^ i) d) from ⟨(i : Int), by simp⟩).symm

theorem power_wrap (d : D) (i : Nat) : (G.face ^ (i % G.arity d)) d = (G.face ^ i) d := by
  change (G.face ^ (i % Function.minimalPeriod G.face d)) d = _
  rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow]
  exact Function.iterate_mod_minimalPeriod_eq

variable [Finite D]

noncomputable def dartTour (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic)
    (nl : G.Bridgeless) (d : D) :
    (graph G hp nl).Tour (turn G) (G.arity d) (vertex G d) where
  val := fun i => vertex G (G.edge ((G.face ^ i) d))
  pos := G.arity_pos d
  edge := fun j _ => ⟨(G.face ^ j) d, vertex_pow G d j, rfl⟩
  next := by
    intro j _
    rw [power_wrap, ← vertex_pow G d j, turn_orbit G simple hp hc, pow_succ', Perm.mul_apply]
  injective := by
    intro i j hi hj eq
    have h := simple _ _ ((vertex_pow G d i).trans (vertex_pow G d j).symm) eq
    apply Function.iterate_injOn_Iio_minimalPeriod (f := (G.face : D → D)) (x := d) hi hj
    simpa only [Perm.iterate_eq_pow] using h
  complete := by
    rintro _ ⟨e, src, rfl⟩
    have near : G.CFace d e := (Quotient.exact src).symm
    obtain ⟨j, hj, he⟩ := List.mem_map.mp ((mem_orbitList).mpr near)
    exact ⟨j, List.mem_range.mp hj, congrArg (fun z => vertex G (G.edge z)) he⟩

noncomputable def vertexTour (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic)
    (nl : G.Bridgeless) {u v : Vertex G} (e : Adjacent G u v) :
    (graph G hp nl).Tour (turn G) (degree G u) u :=
  e.choose_spec.1 ▸ dartTour G simple hp hc nl e.choose

theorem vertexTour_start (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic)
    (nl : G.Bridgeless) {u v : Vertex G} (e : Adjacent G u v) :
    (vertexTour G simple hp hc nl e).val 0 = v := by
  have transport (d : D) (w : Vertex G) (p : vertex G d = w) :
      (p ▸ dartTour G simple hp hc nl d : (graph G hp nl).Tour (turn G) (degree G w) w).val 0 =
      vertex G (G.edge d) := by
    subst w
    simp [dartTour]
  exact (transport e.choose u e.choose_spec.1).trans e.choose_spec.2

/-- Faciality is needed only for triangles meeting the chosen interior. -/
def TrianglesFacial (inside : Vertex G → Prop) : Prop :=
  ∀ {u a b}, inside u → Adjacent G u a → Adjacent G u b → Adjacent G a b →
    turn G u a = b ∨ turn G u b = a

noncomputable def rotation (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic)
    (nl : G.Bridgeless) (inside : Vertex G → Prop) (facial : TrianglesFacial G inside) :
    (graph G hp nl).Rotation inside where
  degree := degree G
  turn := turn G
  triEdge := fun h => (triangleRules G simple hp hc h).1
  rotate := fun h => (triangleRules G simple hp hc h).2
  tour := vertexTour G simple hp hc nl
  start := vertexTour_start G simple hp hc nl
  facial := facial

end Recolor.Separation
