import unavoidability.Contacts
import ambient.Rotation
import ambient.Minimal

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation
variable {D : Type} [Finite D] (G : Hypermap D)

noncomputable def primalLinks (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic) :
    CyclicLinks (Vertex G) (Adjacent G) where
  ring v := (orbitList G.face v.out).map fun d => vertex G (G.edge d)
  nodup v := (nodup_orbitList _ _).map_on (fun x hx y hy h =>
    simple x y (Quotient.sound ((mem_orbitList.mp hx).symm.trans (mem_orbitList.mp hy))) h)
  links v := by
    apply Hypermap.isCyclicChain_of_rel_getElem
    intro i k hi hk hki
    simp only [List.length_map, length_orbitList] at hki
    simp only [List.getElem_map, orbitList, List.getElem_range]
    change k = (i+1) % G.arity v.out at hki
    rw [hki, power_wrap, pow_succ', Perm.mul_apply]
    let y := (G.face ^ i) v.out
    change Adjacent G (vertex G (G.edge y)) (vertex G (G.edge (G.face y)))
    rw [← turn_orbit G simple hp hc]
    exact (triangleRules G simple hp hc (show Adjacent G (vertex G y) (vertex G (G.edge y)) from ⟨y,rfl,rfl⟩)).1
  complete v w := by
    constructor
    · rintro h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact ⟨d,(Quotient.sound (mem_orbitList.mp hd).symm).trans v.out_eq,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      exact List.mem_map_of_mem (mem_orbitList.mpr (Quotient.exact (v.out_eq.trans hd.symm)))

theorem primal_connected (hconn : G.Connected) (u v : Vertex G) : Relation.ReflTransGen (Adjacent G) u v := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨y,rfl⟩ := Quotient.exists_rep v
  have walk := G.connected_clink hconn x y
  induction walk with
  | refl => exact .refl
  | @tail a b _w e ih =>
    rcases e with en | ef
    · rw [en] at ih
      exact ih.tail ((adjacent_iff G).mpr (G.adj_node b))
    · have eq : vertex G a = vertex G b := Quotient.sound (ef ▸ G.cface_face a)
      change Relation.ReflTransGen (Adjacent G) (vertex G x) (vertex G b)
      rw [← eq]
      exact ih

/-- The predecessor and successor are the only cycle vertices in the link of
    a boundary vertex of a chordless cycle. -/
theorem boundary_two {vs : List (Vertex G)} (hr : 3 ≤ vs.length ∧ vs.length ≤ 5)
    (hn : vs.Nodup) (hp : G.Plain) (edge : ∀ i : Fin vs.length, Adjacent G (vs.get i)
      (vs.get ⟨(i.val+1)%vs.length,Nat.mod_lt _ (by omega)⟩))
    (chord : ∀ i j : Fin vs.length, Adjacent G vs[i.val] vs[j.val] →
      (i.val+1)%vs.length = j.val ∨ (j.val+1)%vs.length = i.val) :
    ∀ v ∈ vs, ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b ∧ Adjacent G v a ∧ Adjacent G v b ∧
      ∀ w ∈ vs, Adjacent G v w → w = a ∨ w = b := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  let n := vs.length
  let p : Fin vs.length := ⟨(i+n-1)%n, Nat.mod_lt _ (by omega)⟩
  let q : Fin vs.length := ⟨(i+1)%n, Nat.mod_lt _ (by omega)⟩
  have idx : ∀ k : Fin 6, ∀ j : Fin k.val, 3 ≤ k.val →
      ((j.val+k.val-1)%k.val + 1)%k.val = j.val ∧
      (j.val+k.val-1)%k.val ≠ (j.val+1)%k.val ∧
      (∀ u : Fin k.val, (u.val+1)%k.val = j.val → u.val = (j.val+k.val-1)%k.val) := by decide
  obtain ⟨back,ne,inv⟩ := idx ⟨n,by omega⟩ ⟨i,hi⟩ hr.1
  refine ⟨vs[p.val], List.getElem_mem _, vs[q.val], List.getElem_mem _, ?_, ?_, edge ⟨i,hi⟩, ?_⟩
  · exact fun h => ne (hn.getElem_inj_iff.mp h)
  · apply adjacent_symm G hp
    have h := edge p
    change (p.val+1)%vs.length = i at back
    change Adjacent G vs[p.val] vs[(p.val+1)%vs.length] at h
    simpa only [back] using h
  · intro w hw e
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hw
    rcases chord ⟨i,hi⟩ ⟨j,hj⟩ e with hj' | hj'
    · exact .inr (by have : q.val = j := hj'; simp [this])
    · exact .inl (by have : j = p.val := inv ⟨j,hj⟩ hj'; simp [this])

/-- Oriented geometric data retained when a graph cut is chosen by minimality.
    The inner side is the face disk of the ring. -/
def RealizedCut (C : Cut (Adjacent G)) : Prop :=
  ∃ r : List D, G.Scycle G.Rlink r ∧ r.length = C.ring.length ∧
    (∀ x, G.Fband r x ↔ vertex G x ∈ C.ring) ∧
    (∀ x, vertex G x ∈ C.inner ↔ G.DiskF r x) ∧
    (∀ x, vertex G x ∈ C.outer ↔ G.DiskFC r x) ∧
    (∀ x ∈ r, ¬ G.Fband r (G.node x) ∧ ¬ G.Fband r (G.node (G.edge x)))

theorem realized_reverse (hG : G.PlanarPlainCubicConnected) (C : Cut (Adjacent G))
    (h : RealizedCut G C) : RealizedCut G (C.reverse (adjacent_symm G hG.base.base.plain)) := by
  obtain ⟨r,hr,hlen,hb,hi,ho,third⟩ := h
  have hp := hG.base.base.plain
  have proper := Hypermap.properRing_of_two_lt_length G (r := r) (by have := C.range.1; omega)
  refine ⟨G.revRing r, Hypermap.scycle_revRing hp hr, (Hypermap.length_revRing _).trans hlen,
    fun x => (Hypermap.fband_revRing hp hr).trans (hb x), ?_, ?_, ?_⟩
  · exact fun x => (ho x).trans (Hypermap.diskF_revRing hG.planar hp hG.base.connected hr proper).symm
  · exact fun x => (hi x).trans (Hypermap.diskFC_revRing hG.planar hp hG.base.connected hr proper).symm
  · intro x hx
    have ht := third (G.edge x) ((Hypermap.mem_revRing hp).mp hx)
    simp only [hp.edge_edge] at ht
    simpa only [Hypermap.fband_revRing hp hr] using ht.symm

/-- Every nonfacial triangle and every induced four- or five-cycle with no
    internal triangular face yields a cut with two connected sides. -/
theorem cut_of_short_realized (hG : G.PlanarPlainCubicConnected) (simple : SimpleEdges G)
    (vs : List (Vertex G)) (hr : 3 ≤ vs.length ∧ vs.length ≤ 5) (hn : vs.Nodup)
    (edge : ∀ i : Fin vs.length, Adjacent G (vs.get i)
      (vs.get ⟨(i.val+1)%vs.length,Nat.mod_lt _ (by omega)⟩))
    (chord : ∀ i j : Fin vs.length, Adjacent G vs[i.val] vs[j.val] →
      (i.val+1)%vs.length = j.val ∨ (j.val+1)%vs.length = i.val)
    (noFace : ∀ u ∈ vs, ∀ v ∈ vs, Adjacent G u v → turn G u v ∉ vs) :
    ∃ C : Cut (Adjacent G), C.ring = vs ∧ RealizedCut G C := by
  classical
  let hp := hG.base.base.plain
  let hc := hG.base.base.cubic
  obtain ⟨r, rin, rmap⟩ := ring_of_cycle G (by omega) hn edge
  have n : 3 ≤ r.length := by simpa [← rmap] using hr.1
  have thirds (x : D) (hx : x ∈ r) : ¬G.Fband r (G.node x) ∧ ¬G.Fband r (G.node (G.edge x)) := by
    have v0 : vertex G x ∈ vs := rmap ▸ List.mem_map_of_mem hx
    have v1 : vertex G (G.edge x) ∈ vs := by
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      have hk := Nat.mod_lt (i+1) (show 0 < r.length by omega)
      have hh := Hypermap.rel_getElem_succ rin.1 hi hk rfl
      rw [← rmap]
      exact List.mem_map.mpr ⟨_, List.getElem_mem hk, (Quotient.sound (s := SameCycle.setoid G.face) hh).symm⟩
    have e : Adjacent G (vertex G x) (vertex G (G.edge x)) := ⟨x,rfl,rfl⟩
    have t (d : D) : turn G (vertex G d) (vertex G (G.edge d)) = vertex G (G.node (G.edge d)) := by
      rw [turn_dart G simple, triangleStep, hp.edge_edge]
    have t' := t (G.edge x)
    simp only [hp.edge_edge] at t'
    constructor
    · intro h
      exact noFace _ v1 _ v0 (adjacent_symm G hp e) (t' ▸ (rmap ▸ G.mem_map_quotient_iff_fband.mpr h))
    · intro h
      exact noFace _ v0 _ v1 e ((t x) ▸ (rmap ▸ G.mem_map_quotient_iff_fband.mpr h))
  obtain ⟨s,si,so⟩ := (rmap ▸ sides_of_ring_exact G hG.planar hp hc rin n thirds :
    ∃ s : Sides G vs, (∀ x, vertex G x ∈ s.inside ↔ G.DiskF r x) ∧
      (∀ x, vertex G x ∈ s.outside ↔ G.DiskFC r x))
  have two := boundary_two G hr hn hp edge chord
  have sym := @adjacent_symm D G hp
  refine ⟨⟨vs,s.inside,s.outside,hn,hr,edge,chord,s.partition,s.disjoint,(fun hi ho => s.separated hi ho),s.touchesInner,s.touchesOuter,?_,?_⟩,rfl,?realized⟩
  · exact connected_side (@sym) (primalLinks G simple hp hc) (primal_connected G hG.base.connected)
      (by intro h; simp [h] at hr) s.partition s.disjoint s.separated s.touchesOuter s.touchesInner two
      (s.successive.imp (fun _ _ h => h.1))
  · exact connected_side (@sym) (primalLinks G simple hp hc) (primal_connected G hG.base.connected)
      (by intro h; simp [h] at hr) (fun v => or_comm.trans (s.partition v)) s.disjoint.symm
      (fun ⦃_ _⦄ ho hi e => s.separated hi ho (sym e)) s.touchesInner s.touchesOuter two (s.successive.imp (fun _ _ h => h.2))
  case realized =>
    exact ⟨r,rin,by simpa using congrArg List.length rmap, fun x => rmap ▸ G.mem_map_quotient_iff_fband.symm,
      si,so,thirds⟩

end Recolor.Separation
