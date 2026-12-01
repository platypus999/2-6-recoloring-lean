import unavoidability.Sphere

open FourColor Equiv Equiv.Perm
namespace Recolor.Discharging
open Degree
open scoped Classical

theorem flow_range (a b u v : Degree) : 0 ≤ flow a b u v ∧ flow a b u v ≤ 6 := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

section Flags
variable {D : Type*} [Fintype D] [DecidableEq D] (G : Hypermap D)

/-- Oriented edges with source in S and destination in T. Membership in a
    set of vertices is represented by its set of incident darts. -/
def flags (S T : Finset D) : Finset D := S.filter (fun a => G.edge a ∈ T)

theorem flags_reverse (hp : G.Plain) (S T : Finset D) :
    (flags G S T).map G.edge.toEmbedding = flags G T S := by
  ext x
  simp only [flags, Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    exact ⟨he, by simpa only [hp.edge_edge] using hy⟩
  · rintro ⟨hx, he⟩
    exact ⟨G.edge x, ⟨he, by simpa only [hp.edge_edge] using hx⟩, hp.edge_edge x⟩

theorem flags_partition (S T : Finset D) :
    (flags G S T).card + (flags G S Tᶜ).card = S.card := by
  simpa [flags] using Finset.card_filter_add_card_filter_not (s := S) (fun a => G.edge a ∈ T)

/-- Internal transfers cancel exactly. The loss to the outside is at most six
    units per edge crossing the boundary, i.e. 3/7 in the paper's units. -/
theorem cut_flow_bound (hp : G.Plain) (S : Finset D) (f : D → Degree) :
    -6*((flags G S Sᶜ).card : Int) ≤ ∑ x ∈ S, dartGain G f x := by
  have hsplit : (∑ x ∈ flags G S S, dartGain G f x) +
      (∑ x ∈ flags G S Sᶜ, dartGain G f x) = ∑ x ∈ S, dartGain G f x := by
    simpa [flags] using Finset.sum_filter_add_sum_filter_not S (fun a => G.edge a ∈ S) (dartGain G f)
  have hz : (∑ x ∈ flags G S S, dartGain G f x) = 0 := by
    unfold dartGain
    rw [Finset.sum_sub_distrib]
    have h := Finset.sum_map (flags G S S) G.edge.toEmbedding (dartOut G f)
    rw [flags_reverse G hp] at h
    exact sub_eq_zero.mpr h.symm
  have he : ∀ x : D, (-6 : Int) ≤ dartGain G f x := by
    intro x
    unfold dartGain dartOut
    have h0 := (flow_range (f (G.edge x)) (f (G.edge (G.edge x))) (f (G.node (G.edge x))) (f (G.node (G.edge (G.edge x))))).1
    have h6 := (flow_range (f x) (f (G.edge x)) (f (G.node x)) (f (G.node (G.edge x)))).2
    omega
  have hsum : (∑ _x ∈ flags G S Sᶜ, (-6 : Int)) ≤ ∑ x ∈ flags G S Sᶜ, dartGain G f x :=
    Finset.sum_le_sum fun x _ => he x
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  omega

theorem cut_flow_strict (hp : G.Plain) (S : Finset D) (f : D → Degree)
    (special : ∃ x ∈ flags G S Sᶜ, -6 < dartGain G f x) :
    -6*((flags G S Sᶜ).card : Int) < ∑ x ∈ S, dartGain G f x := by
  have hsplit : (∑ x ∈ flags G S S, dartGain G f x) +
      (∑ x ∈ flags G S Sᶜ, dartGain G f x) = ∑ x ∈ S, dartGain G f x := by
    simpa [flags] using Finset.sum_filter_add_sum_filter_not S (fun a => G.edge a ∈ S) (dartGain G f)
  have hz : (∑ x ∈ flags G S S, dartGain G f x) = 0 := by
    unfold dartGain
    rw [Finset.sum_sub_distrib]
    have h := Finset.sum_map (flags G S S) G.edge.toEmbedding (dartOut G f)
    rw [flags_reverse G hp] at h
    exact sub_eq_zero.mpr h.symm
  have he : ∀ x : D, (-6 : Int) ≤ dartGain G f x := by
    intro x
    unfold dartGain dartOut
    have h0 := (flow_range (f (G.edge x)) (f (G.edge (G.edge x))) (f (G.node (G.edge x))) (f (G.node (G.edge (G.edge x))))).1
    have h6 := (flow_range (f x) (f (G.edge x)) (f (G.node x)) (f (G.node (G.edge x)))).2
    omega
  have hsum : (∑ _x ∈ flags G S Sᶜ, (-6 : Int)) < ∑ x ∈ flags G S Sᶜ, dartGain G f x :=
    Finset.sum_lt_sum (fun x _ => he x) special
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  omega

theorem complement_count (hp : G.Plain) (S : Finset D) :
    (flags G Sᶜ Sᶜ).card + (flags G S Sᶜ).card + S.card = Nat.card D := by
  have he := congrArg Finset.card (flags_reverse G hp S Sᶜ)
  simp only [Finset.card_map] at he
  have hpart := flags_partition G Sᶜ S
  have hcard := Finset.card_add_card_compl S
  rw [Nat.card_eq_fintype_card]
  omega

end Flags

section Disk
variable {D : Type*} [Fintype D] [DecidableEq D] (G : Hypermap D)

omit [Fintype D] [DecidableEq D] in
theorem fband_cface {p : List D} {x y : D} (h : G.CFace x y) :
    G.Fband p x ↔ G.Fband p y :=
  ⟨fun ⟨z,hz,hxz⟩ => ⟨z,hz,h.symm.trans hxz⟩, fun ⟨z,hz,hyz⟩ => ⟨z,hz,h.trans hyz⟩⟩

/-- All boundary vertices have artificial degree at least eight for the flow
    rules (11 in the paper). Interior vertices have their true degree. -/
noncomputable def marked (r : List D) (x : D) : Degree :=
  if G.Fband r x then eightPlus else degreeClass (G.arity x)

theorem marked_cface (r : List D) {x y : D} (h : G.CFace x y) :
    marked G r x = marked G r y := by
  simp only [marked, fband_cface G h, G.arity_cface h]

/-- Extend the given simple boundary list to a transversal of all faces. -/
theorem complete_boundary {r : List D} (hs : G.Simple r) :
    ∃ us : List D, G.Simple (r++us) ∧ (∀ x, G.Fband (r++us) x) ∧
      (∀ x, G.Fband us x ↔ ¬ G.Fband r x) := by
  obtain ⟨t, ht, ha⟩ := G.exists_face_transversal
  let us := t.filter (fun d => decide (¬ G.Fband r d))
  have hmem : ∀ x, G.Fband us x ↔ ¬G.Fband r x := by
    intro x
    constructor
    · rintro ⟨y,hy,hxy⟩
      have h' : ¬G.Fband r y := of_decide_eq_true (List.mem_filter.mp hy).2
      exact fun hx => h' ((fband_cface G hxy).mp hx)
    · intro hx
      obtain ⟨y,hy,hxy⟩ := ha x
      exact ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true (fun hh => hx ((fband_cface G hxy).mpr hh))⟩, hxy⟩
  refine ⟨us, Hypermap.simple_append.mpr ⟨hs, ht.filter _, ?_⟩, ?_, hmem⟩
  · intro x hx hu
    exact (hmem x).mp hu (Hypermap.fband_of_mem hx)
  · intro x
    by_cases hx : G.Fband r x
    · exact Hypermap.fband_append.mpr (.inl hx)
    · exact Hypermap.fband_append.mpr (.inr ((hmem x).mpr hx))

omit [DecidableEq D] in
theorem transversal_length {r : List D} (hs : G.Simple r) (hc : ∀ x, G.Fband r x) :
    r.length = cycleCount G.face := by
  let _ : Fintype (Quotient (SameCycle.setoid G.face)) := Fintype.ofFinite _
  have hq : (r.map (Quotient.mk (SameCycle.setoid G.face))).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨y, hy, hxy⟩ := hc x
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,Quotient.sound hxy.symm⟩)
  have hh := hs.card_faces
  rw [hq, Finset.card_univ] at hh
  simpa [cycleCount, Nat.card_eq_fintype_card] using hh.symm

/-- The directed flags whose sources are strictly inside the disk. -/
noncomputable def interiorDarts (r : List D) : Finset D :=
  Finset.univ.filter (fun x => ¬G.Fband r x)

/-- The two orientations of boundary edges are disjoint on a simple cycle of
    length at least three. -/
theorem boundary_no_reverse {r : List D} (hgeo : G.UcyclePlainQuasicubic r)
    (hs : G.Simple r) (hr : 3 ≤ r.length) {x : D} (hx : x ∈ r) : G.edge x ∉ r := by
  intro hex
  have pred : ∀ z ∈ r, G.edge z ∈ r → G.node (G.edge z) = z := by
    intro z hz hEz
    let t := G.node.symm z
    have ht : G.node t = z := G.node.apply_symm_apply z
    have htr : t ∈ r := (Hypermap.node_mem_iff_mem hgeo.cycle t).mp (ht ▸ hz)
    have hcf : G.CFace (G.edge z) t := by rw [← ht]; exact G.cface_edge_node t
    exact (hs.eq_of_cface hEz htr hcf) ▸ ht
  have h1 := pred x hx hex
  have h2 := pred (G.edge x) hex (by simpa [hgeo.base.plain.edge_edge] using hx)
  rw [hgeo.base.plain.edge_edge] at h2
  have hsubset : r.toFinset ⊆ {x, G.edge x} := by
    intro y hy
    have hxy := (Hypermap.cnode_iff_mem hgeo.cycle hx y).mpr (List.mem_toFinset.mp hy)
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    clear hy hxy
    induction n with
    | zero => simp
    | succ n ih =>
      rcases Finset.mem_insert.mp ih with eq | mem
      · rw [pow_succ', Perm.mul_apply, eq, h2]; simp
      · rw [pow_succ', Perm.mul_apply, Finset.mem_singleton.mp mem, h1]; simp
  have hle := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hgeo.nodup, Finset.card_pair (hgeo.base.plain.edge_ne x).symm] at hle
  omega

/-- A boundary of length c contributes at least 2c oriented boundary-to-boundary darts. -/
theorem border_flag_bound {r : List D} (hgeo : G.UcyclePlainQuasicubic r)
    (hs : G.Simple r) (hr : 3 ≤ r.length) :
    2*r.length ≤ (flags G (interiorDarts G r)ᶜ (interiorDarts G r)ᶜ).card := by
  let b := r.toFinset
  have hdest : ∀ x ∈ r, G.Fband r (G.edge x) := by
    intro x hx
    let t := G.node.symm x
    have ht : G.node t = x := G.node.apply_symm_apply x
    have htr : t ∈ r := (Hypermap.node_mem_iff_mem hgeo.cycle t).mp (ht ▸ hx)
    exact ⟨t,htr,by rw [← ht]; exact G.cface_edge_node t⟩
  have hdisj : Disjoint b (b.map G.edge.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp he
    exact boundary_no_reverse G hgeo hs hr (List.mem_toFinset.mp hy) (List.mem_toFinset.mp hx)
  have hsub : b ∪ b.map G.edge.toEmbedding ⊆ flags G (interiorDarts G r)ᶜ (interiorDarts G r)ᶜ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hrx := List.mem_toFinset.mp hx
      simp [flags, interiorDarts, Hypermap.fband_of_mem hrx, hdest x hrx]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have hry := List.mem_toFinset.mp hy
      simpa [flags, interiorDarts, hdest y hry, hgeo.base.plain.edge_edge] using Hypermap.fband_of_mem (G := G) hry
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, show b.card = r.length from List.toFinset_card_of_nodup hgeo.nodup] at hc
  omega

theorem small_disk_charge_allowance {r : List D} (hgeo : G.UcyclePlainQuasicubicConnected r)
    (plan : G.Planar) (nonempty : r ≠ [])
    (us : List D) (hsu : G.Simple (r++us)) (hall : ∀ x, G.Fband (r++us) x)
    (hint : ∀ x, G.Fband us x ↔ ¬G.Fband r x)
    (hborder : 2*r.length ≤ (flags G (interiorDarts G r)ᶜ (interiorDarts G r)ᶜ).card)
    (extra : Int)
    (lossBound : extra - 6*((flags G (interiorDarts G r) (interiorDarts G r)ᶜ).card : Int) ≤
        (interiorDarts G r).sum (dartGain G (marked G r))) :
    extra + 14*(6-2*(r.length : Int)) + 8*((flags G (interiorDarts G r) (interiorDarts G r)ᶜ).card : Int) ≤
      (us.map fun x => finalCharge (G.arity x) (degreeRim G (marked G r) x)).sum := by
  let S := interiorDarts G r
  have hp := hgeo.base.base.plain
  have heuler := (Hypermap.quasicubic_Euler hgeo nonempty).mp plan
  rw [← transversal_length G hsu hall, List.length_append] at heuler
  have heq : (faceDarts G us).toFinset = S := by
    ext x
    simp [S, interiorDarts, mem_faceDarts, hint]
  have hn := faceDarts_nodup G (Hypermap.simple_append.mp hsu).2.1
  have hlen := List.toFinset_card_of_nodup hn
  rw [heq] at hlen
  have hsz := complement_count G hp S
  have hlocal : ∀ x ∈ us, finalCharge (G.arity x) (degreeRim G (marked G r) x) =
      14*(6-(G.arity x : Int)) + ((orbitList G.face x).map (dartGain G (marked G r))).sum := by
    intro x hxu
    have hx : ¬ G.Fband r x := (hint x).mp (Hypermap.fband_of_mem hxu)
    apply charge_eq_orbit_local G _ (fun h => marked_cface G r h) hp x (by simp [marked,hx])
    intro z hxz
    have hz : z ∉ r := fun hz => hx ⟨z,hz,hxz⟩
    have hz' : G.face (G.edge z) ∉ r := by
      intro hmem
      exact hz (G.edgeK z ▸ FourColor.mem_of_isCyclicChain hgeo.base.cycle hmem)
    have h := hgeo.base.base.quasicubic.node_node_node hz'
    simpa only [G.edgeK] using h
  rw [List.map_congr_left hlocal, sum_potential]
  rw [← List.sum_toFinset _ hn, heq, ← hlen]
  change 2*r.length ≤ (flags G Sᶜ Sᶜ).card at hborder
  change extra + _ + 8*((flags G S Sᶜ).card : Int) ≤ _
  change extra - 6*((flags G S Sᶜ).card : Int) ≤ S.sum (dartGain G (marked G r)) at lossBound
  omega

end Disk
end Recolor.Discharging
