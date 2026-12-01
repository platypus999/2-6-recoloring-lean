import unavoidability.Primal
import unavoidability.Disk

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation
variable {D : Type*} (G : Hypermap D)

/-- A graph cycle lifts to a face-simple ring of the dual hypermap. -/
theorem ring_of_cycle {vs : List (Vertex G)} (hne : 0 < vs.length) (hn : vs.Nodup)
    (h : ∀ i : Fin vs.length,
      Adjacent G vs[i.val] (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ hne⟩)) :
    ∃ r : List D, G.Scycle G.Rlink r ∧ r.map (vertex G) = vs := by
  classical
  let e : Fin vs.length → D := fun i => (h i).choose
  have hsrc (i : Fin vs.length) : vertex G (e i) = vs[i.val] := (h i).choose_spec.1
  have htgt (i : Fin vs.length) : vertex G (G.edge (e i)) = vs.get ⟨(i.val+1)%vs.length,Nat.mod_lt _ hne⟩ :=
    (h i).choose_spec.2
  let r := List.ofFn e
  have hlen : r.length = vs.length := List.length_ofFn
  have hmap : r.map (vertex G) = vs := by
    apply List.ext_getElem (by simpa using hlen)
    intro i h1 h2
    simp only [r, List.getElem_map, List.getElem_ofFn, hsrc]
  refine ⟨r, ⟨?_, G.simple_iff_nodup_map.mpr (hmap ▸ hn)⟩, hmap⟩
  apply Hypermap.isCyclicChain_of_rel_getElem
  intro i k hi hk hki
  rw [hlen] at hi hk hki
  apply Quotient.exact (s := SameCycle.setoid G.face)
  simp only [r, List.getElem_ofFn]
  change vertex G (G.edge (e ⟨i, hi⟩)) = vertex G (e ⟨k, hk⟩)
  rw [htgt, hsrc]
  simp only [hki]
  rfl

/-- A partition of the vertices off a cycle into two sides. For a chordless
    cycle of length at least four each cycle vertex meets both sides. -/
structure Sides (vs : List (Vertex G)) where
  inside : Set (Vertex G)
  outside : Set (Vertex G)
  partition : ∀ x, (x ∈ inside ∨ x ∈ outside) ↔ x ∉ vs
  disjoint : Disjoint inside outside
  separated : ∀ ⦃u v⦄, u ∈ inside → v ∈ outside → ¬ Adjacent G u v
  touchesInner : ∀ v ∈ vs, ∃ w ∈ inside, Adjacent G v w
  touchesOuter : ∀ v ∈ vs, ∃ w ∈ outside, Adjacent G v w
  successive : vs.IsChain (fun a b =>
    (∃ w ∈ inside, Adjacent G a w ∧ Adjacent G b w) ∧
    (∃ w ∈ outside, Adjacent G a w ∧ Adjacent G b w))

section Finite
variable [Finite D]

theorem diskF_cface {r : List D} {x y : D} (hxy : G.CFace x y) : G.DiskF r x ↔ G.DiskF r y := by
  have h := (sameCycle_iff_reflTransGen G.face x y).mp hxy
  clear hxy
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (he ▸ Hypermap.diskF_face_iff.symm)

theorem diskFC_cface {r : List D} {x y : D} (hxy : G.CFace x y) : G.DiskFC r x ↔ G.DiskFC r y := by
  have h := (sameCycle_iff_reflTransGen G.face x y).mp hxy
  clear hxy
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (he ▸ Hypermap.diskFC_face_iff.symm)

private def faceSide (p : D → Prop) (v : Vertex G) : Prop := ∃ x, vertex G x = v ∧ p x

private theorem faceSide_mk (p : D → Prop) (hv : ∀ {x y}, G.CFace x y → (p x ↔ p y))
    (x : D) : faceSide G p (vertex G x) ↔ p x :=
  ⟨fun ⟨_,he,hp⟩ => (hv (Quotient.exact he)).mp hp, fun hx => ⟨x,rfl,hx⟩⟩

/-- The two triangular faces incident to an edge give common neighbours of its
    endpoints, one on each side. -/
theorem triangle_incidence (hp : G.Plain) (hc : G.Cubic) (x : D) :
    (Adjacent G (vertex G x) (vertex G (G.node x)) ∧
     Adjacent G (vertex G (G.edge x)) (vertex G (G.node x))) ∧
    (Adjacent G (vertex G x) (vertex G (G.node (G.edge x))) ∧
     Adjacent G (vertex G (G.edge x)) (vertex G (G.node (G.edge x)))) := by
  have common (y : D) : Adjacent G (vertex G y) (vertex G (G.node y)) ∧
        Adjacent G (vertex G (G.edge y)) (vertex G (G.node y)) := by
    refine ⟨(adjacent_iff G).mpr (hp.adj_symm (G.adj_node y)), (adjacent_iff G).mpr ?_⟩
    have h := G.adj_node (G.node y)
    rw [hc.node_node] at h
    exact (Hypermap.adj_congr_left (G.cface_face (G.edge y)) (G.node y)).mpr h
  exact ⟨common x, by simpa [hp.edge_edge, and_comm] using common (G.edge x)⟩

/-- A simple ring whose incident triangles have their third vertices off the ring
    gives a graph separator. This uses the genus-zero disk theorem. -/
theorem sides_of_ring_exact (hplan : G.Planar) (hp : G.Plain) (hcu : G.Cubic) {r : List D}
    (hr : G.Scycle G.Rlink r) (hlen : 3 ≤ r.length)
    (third : ∀ x ∈ r, ¬G.Fband r (G.node x) ∧ ¬G.Fband r (G.node (G.edge x))) :
    ∃ s : Sides G (r.map (vertex G)), (∀ x, vertex G x ∈ s.inside ↔ G.DiskF r x) ∧
      (∀ x, vertex G x ∈ s.outside ↔ G.DiskFC r x) := by
  let I : Set (Vertex G) := faceSide G (G.DiskF r)
  let O : Set (Vertex G) := faceSide G (G.DiskFC r)
  have hI (x : D) : vertex G x ∈ I ↔ G.DiskF r x := faceSide_mk G _ (diskF_cface G) x
  have hO (x : D) : vertex G x ∈ O ↔ G.DiskFC r x := faceSide_mk G _ (diskFC_cface G) x
  have parts (x : D) : (vertex G x ∈ I ∨ vertex G x ∈ O) ↔ vertex G x ∉ r.map (vertex G) := by
    rw [hI, hO, G.mem_map_quotient_iff_fband]
    exact ⟨fun t => t.elim (fun h => h.2) (fun h => h.2), Hypermap.diskF_or_diskFC⟩
  refine ⟨⟨I,O,?_,?_,?_,?_,?_,?_⟩, hI, hO⟩
  · intro v; exact Quotient.inductionOn v parts
  · apply Set.disjoint_left.mpr
    intro v
    refine Quotient.inductionOn v fun x hi ho => ?_
    exact ((hO x).mp ho).1 ((hI x).mp hi).1
  · intro u v hu hv ⟨e,he,he'⟩
    subst u; subst v
    have heInside := Hypermap.diskE_edge_of_diskF hplan hr ((hI e).mp hu)
    exact ((hO _).mp hv).1 heInside.1
  · intro v hvs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hvs
    refine ⟨vertex G (G.node x), (hI _).mpr ⟨Hypermap.diskN_node_iff.mpr (Hypermap.diskN_of_mem hx), (third x hx).1⟩,
      (triangle_incidence G hp hcu x).1.1⟩
  · intro v hvs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hvs
    have hout := Hypermap.diskN_edge_ring hplan hp hr (Hypermap.properRing_of_two_lt_length G (by omega)) hx
    refine ⟨vertex G (G.node (G.edge x)), (hO _).mpr ⟨?_, (third x hx).2⟩, (triangle_incidence G hp hcu x).2.1⟩
    exact fun hh => hout (Hypermap.diskN_node_iff.mp hh)
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i+1 < r.length := by simpa using hi
    have hs : G.Rlink r[i] r[i+1] := Hypermap.rel_getElem_succ hr.1 (by omega) hi' (Nat.mod_eq_of_lt hi').symm
    have q : vertex G (G.edge r[i]) = vertex G r[i+1] := Quotient.sound hs
    simp only [List.getElem_map]
    rw [← q]
    have hx : r[i] ∈ r := List.getElem_mem (by omega)
    have facets := triangle_incidence G hp hcu r[i]
    have hout := Hypermap.diskN_edge_ring hplan hp hr (Hypermap.properRing_of_two_lt_length G (by omega)) hx
    exact ⟨⟨_, (hI _).mpr ⟨Hypermap.diskN_node_iff.mpr (Hypermap.diskN_of_mem hx), (third _ hx).1⟩, facets.1⟩,
      ⟨_, (hO _).mpr ⟨fun hh => hout (Hypermap.diskN_node_iff.mp hh), (third _ hx).2⟩, facets.2⟩⟩

theorem sides_of_ring (hplan : G.Planar) (hp : G.Plain) (hcu : G.Cubic) {r : List D}
    (hr : G.Scycle G.Rlink r) (hlen : 3 ≤ r.length)
    (third : ∀ x ∈ r, ¬G.Fband r (G.node x) ∧ ¬G.Fband r (G.node (G.edge x))) :
    Nonempty (Sides G (r.map (vertex G))) := by
  obtain ⟨s,-,-⟩ := sides_of_ring_exact G hplan hp hcu hr hlen third
  exact ⟨s⟩

/-- If the subgraph on a cycle has no triangle, neither incident triangle at
    any rim edge can have its third vertex on the rim. -/
theorem sides_of_cycle (hplan : G.Planar) (hp : G.Plain) (hcu : G.Cubic)
    {vs : List (Vertex G)} (hlen : 3 ≤ vs.length) (hn : vs.Nodup)
    (edges : ∀ i : Fin vs.length, Adjacent G vs[i.val]
      (vs.get ⟨(i.val+1)%vs.length,Nat.mod_lt _ (by omega)⟩))
    (triangleFree : ∀ u ∈ vs, ∀ v ∈ vs, Adjacent G u v → ∀ w ∈ vs,
        Adjacent G u w → ¬ Adjacent G v w) :
    Nonempty (Sides G vs) := by
  classical
  obtain ⟨r, hr, hm⟩ := ring_of_cycle G (by omega) hn edges
  have hlen' : 3 ≤ r.length := by simpa [← hm] using hlen
  rw [← hm]
  apply sides_of_ring G hplan hp hcu hr hlen'
  intro x hx
  have hxv : vertex G x ∈ vs := hm ▸ List.mem_map_of_mem hx
  have hev : vertex G (G.edge x) ∈ vs := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    have hk := Nat.mod_lt (i+1) (show 0 < r.length by omega)
    have hh := Hypermap.rel_getElem_succ hr.1 hi hk rfl
    rw [← hm]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hk, (Quotient.sound (s := SameCycle.setoid G.face) hh).symm⟩
  have e : Adjacent G (vertex G x) (vertex G (G.edge x)) := ⟨x,rfl,rfl⟩
  have t := triangleFree _ hxv _ hev e
  have f (w : D) (a : Adjacent G (vertex G x) (vertex G w)) (b : Adjacent G (vertex G (G.edge x)) (vertex G w)) :
      ¬G.Fband r w := fun hw => t _ (hm ▸ G.mem_map_quotient_iff_fband.mpr hw) a b
  have ht := triangle_incidence G hp hcu x
  exact ⟨f _ ht.1.1 ht.1.2, f _ ht.2.1 ht.2.2⟩

end Finite
end Recolor.Separation
