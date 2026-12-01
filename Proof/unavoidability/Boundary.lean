import unavoidability.ChartCuts
import unavoidability.CrossPairs

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation

variable {D : Type} [Finite D] (G : Hypermap D)
open scoped Classical

/-- Ordered boundary/interior vertex incidences. -/
noncomputable def boundaryPairs (C : Cut (Adjacent G)) : Finset (Vertex G × Vertex G) := by
  classical
  let _ : Fintype (Vertex G) := Fintype.ofFinite _
  exact Finset.univ.filter (fun uw => uw.1 ∈ C.ring ∧ uw.2 ∈ C.inner ∧ Adjacent G uw.1 uw.2)

theorem mem_boundaryPairs {C : Cut (Adjacent G)} (u w : Vertex G) :
    (u,w) ∈ boundaryPairs G C ↔ u ∈ C.ring ∧ w ∈ C.inner ∧ Adjacent G u w := by
  classical simp [boundaryPairs]

/-- If the same inner vertex is the actual third vertex of every consecutive
    boundary edge, those facial triangles exhaust its rotation. Connectedness
    then forces it to be the only vertex strictly inside. -/
theorem cap_singleton (C : Cut (Adjacent G)) (simple : SimpleEdges G) (hp : G.Plain)
    (hc : G.Cubic) (nl : G.Bridgeless) (w : Vertex G) (wi : w ∈ C.inner)
    (closed : ∀ v ∈ C.ring, turn G w v ∈ C.ring)
    (base : ∃ v ∈ C.ring, Adjacent G w v) : C.inner.ncard ≤ 1 := by
  classical
  obtain ⟨v,hv,e⟩ := base
  let T := vertexTour G simple hp hc nl e
  have ht (n : Nat) (hn : n < degree G w) : T.val n ∈ C.ring := by
    induction n with
    | zero => simpa only [T, vertexTour_start] using hv
    | succ n ih =>
      have step := T.next n (by omega)
      rw [Nat.mod_eq_of_lt hn] at step
      exact step ▸ closed _ (ih (by omega))
  have only (y : Vertex G) (adj : Adjacent G w y) : y ∈ C.ring := by
    obtain ⟨i,hi,eq⟩ := T.complete y adj
    exact eq ▸ ht i hi
  have sub : C.inner ⊆ {w} := by
    intro y hy
    have walk := C.connectedInner w wi y hy
    induction walk with
    | refl => rfl
    | @tail a b _walk step ih =>
      have aq : a = w := ih step.1
      have mem := only b (aq ▸ step.2.2)
      exact False.elim (((C.parts b).mp (.inl step.2.1)) mem)
  simpa using Set.ncard_le_ncard sub

/-- A short cyclic cut has one distinct boundary incidence at each vertex. For a
    pentagonal cut with at least two interior vertices it has at least seven.
    The strict boundary-flow bound handles the equality case. -/
theorem boundary_pair_lower (hG : G.PlanarPlainCubicConnected) (simple : SimpleEdges G) (nl : G.Bridgeless)
    (C : Cut (Adjacent G)) (bad : C.Bad) (r : List D) (hr : G.Scycle G.Rlink r)
    (len : r.length = C.ring.length)
    (band : ∀ x, G.Fband r x ↔ vertex G x ∈ C.ring)
    (inside : ∀ x, vertex G x ∈ C.inner ↔ G.DiskFC r x)
    (third : ∀ x ∈ r, ¬G.Fband r (G.node x) ∧ ¬G.Fband r (G.node (G.edge x))) :
    C.ring.length ≤ (boundaryPairs G C).card ∧
    (C.ring.length = 5 → 7 ≤ (boundaryPairs G C).card) := by
  classical
  have hp := hG.base.base.plain
  have hc := hG.base.base.cubic
  have pos : 0 < r.length := by have := C.range.1; omega
  let v (i : Fin r.length) := vertex G r[i.val]
  let a (i : Fin r.length) := vertex G (G.node (G.edge r[i.val]))
  let nx (i : Fin r.length) : Fin r.length := ⟨(i.val+1)%r.length,Nat.mod_lt _ pos⟩
  have inj : Function.Injective v := by
    intro i j eq
    apply Fin.ext
    exact hr.nodup.getElem_inj_iff.mp (hr.simple.eq_of_cface (List.getElem_mem i.isLt)
      (List.getElem_mem j.isLt) (Quotient.exact eq))
  have next_vertex (i : Fin r.length) : vertex G (G.edge r[i.val]) = v (nx i) :=
    Quotient.sound (s := SameCycle.setoid G.face) (Hypermap.rel_getElem_succ hr.1 i.isLt (nx i).isLt rfl)
  have ring (i : Fin r.length) : v i ∈ C.ring := (band _).mp (Hypermap.fband_of_mem (List.getElem_mem i.isLt))
  have atip (i : Fin r.length) : a i ∈ C.inner := by
    apply (inside _).mpr
    have proper := Hypermap.properRing_of_two_lt_length G (r := r) (by have := C.range.1; omega)
    have hx := List.getElem_mem i.isLt (l := r)
    exact ⟨fun h => Hypermap.diskN_edge_ring hG.planar hp hr proper hx (Hypermap.diskN_node_iff.mp h),
      (third _ hx).2⟩
  have facets (i : Fin r.length) : Adjacent G (v i) (a i) ∧ Adjacent G (v (nx i)) (a i) := by
    rw [← next_vertex]
    exact (triangle_incidence G hp hc r[i.val]).2
  let T := boundaryPairs G C
  have h1 (i : Fin r.length) : (v i, a i) ∈ T := (mem_boundaryPairs G ..).mpr ⟨ring i,atip i,(facets i).1⟩
  have h2 (i : Fin r.length) : (v (nx i), a i) ∈ T := (mem_boundaryPairs G ..).mpr ⟨ring _,atip i,(facets i).2⟩
  constructor
  · rw [← len]
    let t := Finset.univ.image (fun i : Fin r.length => (v i,a i))
    have n : t.card = r.length := by
      rw [Finset.card_image_of_injective _ (fun i j h => inj (congrArg Prod.fst h)), Finset.card_univ, Fintype.card_fin]
    rw [← n]
    exact Finset.card_le_card (fun e he => by obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp he; exact h1 i)
  · intro five
    have n5 : r.length = 5 := len.trans five
    let j (i : Fin 5) : Fin r.length := Fin.cast n5.symm i
    have nj (i : Fin 5) : j (i + 1) = nx (j i) := by
      apply Fin.ext
      simp [j,nx,Fin.val_add,n5]
    apply five_crossings (v ∘ j) (a ∘ j) (inj.comp (Fin.cast_injective _)) _ T (fun i => h1 (j i))
      (fun i => by simpa only [Function.comp_apply,nj] using h2 (j i))
    intro allsame
    let w := a (j 0)
    have ae (i : Fin r.length) : a i = w := by
      simpa [w, Function.comp_def, j] using allsame (Fin.cast n5 i)
    have next (i : Fin r.length) : turn G w (v i) = v (nx i) := by
      have edge : Adjacent G (v i) (v (nx i)) := ⟨r[i.val],rfl,next_vertex i⟩
      have t := (triangleRules G simple hp hc edge).2.2
      have t' : turn G (v i) (v (nx i)) = a i := by
        rw [← next_vertex]
        change turn G (vertex G r[i.val]) (vertex G (G.edge r[i.val])) = a i
        rw [turn_dart G simple, triangleStep, hp.edge_edge]
      rwa [t', ae] at t
    have close (u : Vertex G) (hu : u ∈ C.ring) : turn G w u ∈ C.ring := by
      obtain ⟨x,rfl⟩ := Quotient.exists_rep u
      obtain ⟨y,hy,hxy⟩ := (band x).mpr hu
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
      have eq : vertex G x = v ⟨i,hi⟩ := Quotient.sound hxy
      change turn G w (vertex G x) ∈ C.ring
      rw [eq, next]
      exact ring _
    have isolated := cap_singleton G C simple hp hc nl w (atip (j 0)) close
      ⟨v (j 0),ring _,adjacent_symm G hp (facets _).1⟩
    have large := (bad.2.2 five).1
    omega

end Recolor.Separation
