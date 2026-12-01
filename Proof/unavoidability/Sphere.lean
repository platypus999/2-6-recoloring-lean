import FourColor.Birkhoff
import FourColor.Discharge
import unavoidability.Local

open FourColor Equiv Equiv.Perm
namespace Recolor.Discharging
open Degree

theorem flow_comm_flanks (u v a b : Degree) : flow u v a b = flow u v b a := by
  cases u <;> cases v <;> cases a <;> cases b <;> decide

/-- Compute a sum of gains as a sum over the corresponding darts. -/
theorem sumGains_eq_map {α} (c : Nat) (rim : List Degree) (f : α → Degree) (q : α → Int)
    (i : Nat) (l : List α)
    (h : ∀ j (hj : j < l.length),
      gain (degreeClass c) (f l[j]) (rim[(i+j+c-1)%c]?.getD five)
        (rim[(i+j+1)%c]?.getD five) = q l[j]) :
    sumGains c rim i (l.map f) = (l.map q).sum := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, sumGains]
    rw [show gain (degreeClass c) (f a) (rim[(i+c-1)%c]?.getD five)
        (rim[(i+1)%c]?.getD five) = q a from by exact h 0 (by simp)]
    congr 1
    apply ih
    intro j hj
    have h' := h (j+1) (by simpa)
    change gain _ (f t[j]) _ _ = q t[j] at h'
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h' 

section Map
variable {D : Type*} [Finite D] (G : Hypermap D)

/-- The clockwise rim about a vertex, represented by a face of the dual cubic map. -/
noncomputable def degreeRim (f : D → Degree) (x : D) : List Degree :=
  (orbitList G.face x).map fun y => f (G.edge y)

/-- Outgoing flow on a dart. The node orbits of its two orientations correspond
    to the two triangular faces incident to the primal edge. -/
def dartOut (f : D → Degree) (y : D) : Int :=
  flow (f y) (f (G.edge y)) (f (G.node y)) (f (G.node (G.edge y)))

def dartGain (f : D → Degree) (y : D) : Int :=
  dartOut G f (G.edge y) - dartOut G f y

omit [Finite D] in
theorem degreeRim_length (f : D → Degree) (x : D) : (degreeRim G f x).length = G.arity x := by
  simp [degreeRim, Hypermap.arity]

omit [Finite D] in
private theorem pow_mod_arity (x : D) (i : Nat) :
    (G.face ^ (i % G.arity x)) x = (G.face ^ i) x := by
  change (G.face ^ (i % Function.minimalPeriod G.face x)) x = (G.face ^ i) x
  rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow]
  exact Function.iterate_mod_minimalPeriod_eq

private theorem rim_get (f : D → Degree) (x : D) (i : Nat) :
    (degreeRim G f x)[i % G.arity x]?.getD five = f (G.edge ((G.face ^ i) x)) := by
  have hj : i % G.arity x < G.arity x := Nat.mod_lt _ (G.arity_pos x)
  rw [List.getElem?_eq_getElem (by rwa [degreeRim_length]), Option.getD_some]
  simp only [degreeRim, orbitList, List.getElem_map, List.getElem_range]
  rw [pow_mod_arity]

private theorem prev_step (x : D) (i : Nat) :
    G.face ((G.face ^ (i + G.arity x - 1)) x) = (G.face ^ i) x := by
  have ha := G.arity_pos x
  have eqn : i + G.arity x - 1 + 1 = i + G.arity x := by omega
  rw [← Perm.mul_apply, ← pow_succ', eqn, pow_add, Perm.mul_apply]
  rw [show (G.face ^ G.arity x) x = x from FourColor.pow_minimalPeriod G.face x]

theorem charge_eq_orbit_local (f : D → Degree) (hf : ∀ {x y}, G.CFace x y → f x = f y)
    (hp : G.Plain) (x : D) (hcenter : f x = degreeClass (G.arity x))
    (ht : ∀ z, G.CFace x z → G.node (G.node z) = G.face (G.edge z)) :
    finalCharge (G.arity x) (degreeRim G f x) =
      14*(6-(G.arity x : Int)) + ((orbitList G.face x).map (dartGain G f)).sum := by
  unfold finalCharge degreeRim
  congr 1
  apply sumGains_eq_map
  intro i hi
  simp only [Nat.zero_add]
  change gain (degreeClass (G.arity x)) (f (G.edge ((orbitList G.face x)[i])))
      ((degreeRim G f x)[(i + G.arity x - 1) % G.arity x]?.getD five)
      ((degreeRim G f x)[(i + 1) % G.arity x]?.getD five) =
    dartGain G f ((orbitList G.face x)[i])
  simp only [orbitList, List.getElem_map, List.getElem_range]
  rw [rim_get, rim_get, pow_succ', Perm.mul_apply]
  let y := (G.face ^ i) x
  have hy : f x = f y := hf (sameCycle_pow_right.mpr (SameCycle.refl _ _))
  have left : G.edge ((G.face ^ (i + G.arity x - 1)) x) = G.node y := by
    rw [← hp.node_face, prev_step]
  have right : f (G.edge (G.face y)) = f (G.node (G.edge y)) := by
    have h : G.face (G.edge (G.face y)) = G.node (G.edge y) := by
      have hz : G.CFace x (G.face y) := (sameCycle_pow_right.mpr (SameCycle.refl _ _)).trans (G.cface_face y)
      rw [← ht (G.face y) hz, hp.node_face]
    exact h ▸ hf (G.cface_face (G.edge (G.face y)))
  change gain (degreeClass (G.arity x)) (f (G.edge y)) _ _ = dartGain G f y
  rw [left, right, ← hcenter, hy]
  simp only [gain, dartGain, dartOut, hp.edge_edge]
  rw [flow_comm_flanks (f (G.edge y)) (f y)]

theorem charge_eq_orbit (f : D → Degree) (hf : ∀ {x y}, G.CFace x y → f x = f y)
    (hp : G.Plain) (ht : G.Cubic) (x : D) (hcenter : f x = degreeClass (G.arity x)) :
    finalCharge (G.arity x) (degreeRim G f x) =
      14*(6-(G.arity x : Int)) + ((orbitList G.face x).map (dartGain G f)).sum :=
  charge_eq_orbit_local G f hf hp x hcenter (fun z _ => ht.node_node z)

/-- Flatten a list of faces to the darts starting at those primal vertices. -/
noncomputable def faceDarts (r : List D) : List D := (r.map (orbitList G.face)).flatten

theorem faceDarts_nodup {r : List D} (hs : G.Simple r) : (faceDarts G r).Nodup := by
  unfold faceDarts
  rw [List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
    exact nodup_orbitList _ _
  · have hs' : r.Pairwise fun x y => ¬ G.CFace x y := hs
    rw [List.pairwise_map]
    exact hs'.imp fun hxy _ hx hy => hxy ((mem_orbitList.mp hx).trans (mem_orbitList.mp hy).symm)

theorem mem_faceDarts {r : List D} {x : D} : x ∈ faceDarts G r ↔ G.Fband r x := by
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    exact ⟨y, hy, (mem_orbitList.mp hx).symm⟩
  · rintro ⟨y, hy, hxy⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hy, mem_orbitList.mpr hxy.symm⟩

omit [Finite D] in
/-- The sum of the local charges over a list of faces, before cancelling darts. -/
theorem sum_potential (f : D → Degree) (r : List D) :
    (r.map fun x => 14*(6-(G.arity x : Int)) + ((orbitList G.face x).map (dartGain G f)).sum).sum =
    84*(r.length : Int) - 14*((faceDarts G r).length : Int) + ((faceDarts G r).map (dartGain G f)).sum := by
  induction r with
  | nil => simp [faceDarts]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [faceDarts, List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.map_append, List.sum_append, length_orbitList, Hypermap.arity, Nat.cast_add, Nat.cast_one]
    ring

/-- Sum of all final charges over a sphere triangulation in units of 1/14. -/
theorem sphere_charge (hG : G.PlanarPlainCubicConnected) {r : List D}
    (hs : G.Simple r) (hc : ∀ x, G.Fband r x) :
    (r.map fun x => finalCharge (G.arity x) (degreeRim G (degreeClass ∘ G.arity) x)).sum = 168 := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let f := degreeClass ∘ G.arity
  have hf : ∀ {x y}, G.CFace x y → f x = f y := fun h => congrArg degreeClass (G.arity_cface h)
  change (r.map (fun x => finalCharge (G.arity x) (degreeRim G f x))).sum = 168
  have heq : (fun x => finalCharge (G.arity x) (degreeRim G f x)) = (fun x =>
      14*(6-(G.arity x : Int)) + ((orbitList G.face x).map (dartGain G f)).sum) :=
    funext fun x => charge_eq_orbit G f hf hG.base.base.plain hG.base.base.cubic x rfl
  rw [heq]
  rw [sum_potential]
  have hn := faceDarts_nodup G hs
  have ha : (faceDarts G r).toFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr ((mem_faceDarts G).mpr (hc x))
  have nd : (faceDarts G r).length = Nat.card D := by
    rw [← List.toFinset_card_of_nodup hn, ha, Finset.card_univ, Nat.card_eq_fintype_card]
  have ng : ((faceDarts G r).map (dartGain G f)).sum = 0 := by
    rw [← List.sum_toFinset _ hn, ha]
    change (∑ x : D, (dartOut G f (G.edge x) - dartOut G f x)) = 0
    rw [Finset.sum_sub_distrib, Equiv.sum_comp G.edge (dartOut G f), sub_self]
  have nr : r.length = cycleCount G.face := by
    let _ : Fintype (Quotient (SameCycle.setoid G.face)) := Fintype.ofFinite _
    have hn' := G.simple_iff_nodup_map.mp hs
    have hq : (r.map (Quotient.mk (SameCycle.setoid G.face))).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro q
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      obtain ⟨y,hy,hxy⟩ := hc x
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,Quotient.sound hxy.symm⟩)
    have hh := List.toFinset_card_of_nodup hn'
    rw [hq, Finset.card_univ, List.length_map] at hh
    simpa [cycleCount, Nat.card_eq_fintype_card] using hh.symm
  have euler := (Hypermap.cubic_Euler hG.base.base.plain hG.base.base.cubic hG.base.connected).mp hG.planar
  rw [nd, nr, ng]
  omega

/-- The Euler and discharging argument, with actual cyclic degrees in an arbitrary
    finite sphere triangulation (represented by its dual plain cubic hypermap). -/
theorem sphere_appears (hG : G.PlanarPlainCubicConnected) (minDeg : ∀ x, 5 ≤ G.arity x) :
    ∃ x, appears (G.arity x) (degreeRim G (degreeClass ∘ G.arity) x) = true := by
  obtain ⟨r,hs,hc⟩ := G.exists_face_transversal
  have hsum := sphere_charge G hG hs hc
  have hp : ∃ x, 0 < finalCharge (G.arity x) (degreeRim G (degreeClass ∘ G.arity) x) := by
    by_contra! h
    have h' : ∀ p : List D, (p.map fun x => finalCharge (G.arity x) (degreeRim G (degreeClass ∘ G.arity) x)).sum ≤ 0 := by
      intro p
      induction p with
      | nil => simp
      | cons x p ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonpos (h x) ih
    have hh := h' r
    omega
  obtain ⟨x,hx⟩ := hp
  have hlen := degreeRim_length G (degreeClass ∘ G.arity) x
  refine ⟨x, localCheck _ _ (minDeg x) ?_ hlen hx⟩
  by_contra! hh
  exact (not_lt_of_ge hx.le) (largeCenter _ _ hlen hh)

end Map
end Recolor.Discharging
