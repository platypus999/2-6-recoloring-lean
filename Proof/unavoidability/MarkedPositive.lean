import unavoidability.Boundary
import unavoidability.Transfer

open FourColor Equiv Equiv.Perm
open Recolor.Discharging
namespace Recolor.Separation

section Snip
variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
    {r : List D} (plan : G.Planar) (hr : G.Scycle G.Rlink r)
open scoped Classical
local notation "H" => Hypermap.snipRem G r plan hr
local notation "R" => G.sniprRing r
local notation "S" => interiorDarts (H) (R)
local notation "A" => {x : D // ¬G.DiskE r x}

theorem rem_inside_darts (C : Cut (Adjacent G))
    (inside : ∀ x, vertex G x ∈ C.inner ↔ G.DiskFC r x) (v : A) :
    v ∈ S ↔ vertex G v.val ∈ C.inner := by
  simp only [interiorDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (rem_interior G plan hr v).trans (inside v.val).symm

/-- Each crossing incidence of the original graph gives a distinct crossing
    flag in the cut map. -/
theorem rem_crossings (hp : G.Plain) (C : Cut (Adjacent G))
    (inside : ∀ x, vertex G x ∈ C.inner ↔ G.DiskFC r x) :
    (boundaryPairs G C).card ≤ (flags (H) (S) (S)ᶜ).card := by
  classical
  let fv (d : A) := (vertex G (G.edge d.val), vertex G d.val)
  let t := flags (H) (S) (S)ᶜ
  have hsub : boundaryPairs G C ⊆ t.image fv := by
    rintro ⟨b,u⟩ h
    obtain ⟨hb,hu,d,hd,he⟩ := (mem_boundaryPairs G b u).mp h
    have hIn : G.DiskFC r (G.edge d) := (inside _).mp (he ▸ hu)
    let e : A := ⟨G.edge d, fun h => hIn.1 h.1⟩
    have eedge : ((H).edge e).val = d := hp.edge_edge d
    apply Finset.mem_image.mpr
    refine ⟨e, Finset.mem_filter.mpr ⟨(rem_inside_darts G plan hr C inside e).mpr (he ▸ hu), ?_⟩, ?_⟩
    · apply Finset.mem_compl.mpr
      intro hh
      have hI := (rem_inside_darts G plan hr C inside _).mp hh
      rw [eedge,hd] at hI
      exact (C.parts b).mp (.inl hI) hb
    · change (vertex G (G.edge (G.edge d)), vertex G (G.edge d)) = (b,u)
      rw [hp.edge_edge,hd,he]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- With two marked high boundary endpoints on a triangle, at least one
    crossing flag has net loss strictly less than 6. -/
theorem rem_strict (hG : G.PlanarPlainCubicConnected) (rlen : 3 ≤ r.length)
    (third : ∀ x ∈ r, ¬G.Fband r (G.node x) ∧ ¬G.Fband r (G.node (G.edge x))) :
    ∃ a ∈ flags (H) (S) (S)ᶜ, -6 < dartGain (H) (marked (H) (R)) a := by
  classical
  have hp := hG.base.base.plain
  have hc := hG.base.base.cubic
  have hrne : r ≠ [] := by intro hh; simp [hh] at rlen
  let x := r.head hrne
  have hx : x ∈ r := List.head_mem hrne
  let d := G.node (G.edge x)
  have hn : ¬G.DiskN r (G.edge x) :=
    Hypermap.diskN_edge_ring plan hp hr (Hypermap.properRing_of_two_lt_length G (by omega)) hx
  have hdin : G.DiskFC r d := ⟨fun h => hn (Hypermap.diskN_node_iff.mp h), (third x hx).2⟩
  let a : A := ⟨d,fun h => hdin.1 h.1⟩
  have ea : G.Fband r (G.edge d) := by
    obtain ⟨i,hi,hix⟩ := List.getElem_of_mem hx
    have hk := Nat.mod_lt (i+1) (show 0 < r.length by omega)
    have hlink := Hypermap.rel_getElem_succ hr.1 hi hk rfl
    rw [hix] at hlink
    exact ⟨_,List.getElem_mem hk,(G.cface_edge_node (G.edge x)).trans hlink⟩
  have hbE : (H).Fband R ((H).edge a) := (rem_band G plan hr _).mpr ea
  have hdnot : d ∉ r := fun hh => hdin.2 (Hypermap.fband_of_mem hh)
  have na : ((H).node a).val = G.face x := by
    change G.sniprNode r d = G.face x
    rw [Hypermap.sniprNode_of_not_mem hdnot]
    change G.node (G.node (G.edge x)) = _
    rw [hc.node_node, hp.edge_edge]
  have hbN : (H).Fband R ((H).node a) := (rem_band G plan hr _).mpr <| by
    rw [na]
    exact ⟨x,hx,(G.cface_face x).symm⟩
  refine ⟨a, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [interiorDarts, (rem_interior G plan hr a).mpr hdin]
  · simp [interiorDarts,hbE]
  · have plainH := (rem_geometry G plan hr hp hc hG.base.connected hrne).base.base.plain
    simp only [dartGain,dartOut,plainH.edge_edge]
    rw [show marked (H) (R) ((H).edge a) = .eightPlus by simp [marked,hbE],
      show marked (H) (R) ((H).node a) = .eightPlus by simp [marked,hbN]]
    cases marked (H) (R) a <;> cases marked (H) (R) ((H).node ((H).edge a)) <;> decide

end Snip

open scoped Classical
set_option maxHeartbeats 1200000

private theorem sum_nonpositive {T : Type*} (us : List T) (f : T → Int)
    (h : ∀ x ∈ us, f x ≤ 0) : (us.map f).sum ≤ 0 := by
  induction us with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_nonpos (h x List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- Every bad realized cut has a positive interior center, with precisely the
    marked cyclic degree word of the original sphere triangulation. -/
theorem marked_cut_match {D : Type} [Finite D] (G : Hypermap D) (hG : G.PlanarPlainCubicConnected)
    (simple : SimpleEdges G) (nl : G.Bridgeless) (md : ∀ d, 5 ≤ G.arity d)
    (C : Cut (Adjacent G)) (bad : C.Bad) (realized : RealizedCut G C) :
    ∃ d, vertex G d ∈ C.inner ∧ appears (G.arity d) (degreeRim G
      (fun x => if vertex G x ∈ C.ring then .eightPlus else degreeClass (G.arity x)) d) = true := by
  classical
  let _ : Fintype D := Fintype.ofFinite _
  obtain ⟨r,hr,len,band,-,inside,third⟩ := realized_reverse G hG C realized
  change r.length = C.ring.length at len
  change ∀ x, G.Fband r x ↔ vertex G x ∈ C.ring at band
  change ∀ x, vertex G x ∈ C.inner ↔ G.DiskFC r x at inside
  let H := Hypermap.snipRem G r hG.planar hr
  let R := G.sniprRing r
  let S := interiorDarts H R
  let t := flags H S Sᶜ
  have n : 3 ≤ r.length := by have := C.range.1; omega
  have pne : r ≠ [] := by intro h; simp [h] at n
  have geom := rem_geometry G hG.planar hr hG.base.base.plain hG.base.base.cubic hG.base.connected pne
  have simpleR := rem_simple G hG.planar hr
  have rlen : R.length = r.length := by
    simpa only [List.length_map,List.length_reverse] using congrArg List.length (Hypermap.map_sniprRing (G := G) (r := r))
  have ne : R ≠ [] := by intro eq; simp [eq] at rlen; omega
  obtain ⟨us,hu,ht,hs⟩ := complete_boundary H simpleR
  have cBound := boundary_pair_lower G hG simple nl C bad r hr len band inside third
  have kBound := rem_crossings G hG.planar hr hG.base.base.plain C inside
  change (boundaryPairs G C).card ≤ t.card at kBound
  have hpos : 0 < 1 + 14*(6-2*(R.length : Int)) + 8*(t.card : Int) := by
    have hh := C.range
    by_cases h : C.ring.length = 5
    · have := cBound.2 h; omega
    · have := cBound.1; omega
  have strict := cut_flow_strict H geom.base.base.plain S (marked H R)
    (rem_strict G hG.planar hr hG n third)
  have nr : 3 ≤ R.length := by rw [rlen]; exact n
  have loss : 1 - 6*(t.card : Int) ≤ S.sum (dartGain H (marked H R)) := by
    change -6*(t.card : Int) < S.sum (dartGain H (marked H R)) at strict
    omega
  have upper := small_disk_charge_allowance H geom (Hypermap.planar_snipRem hG.planar hr) ne us hu ht hs
    (border_flag_bound H geom.base simpleR nr) 1 loss
  let f := fun x => finalCharge (H.arity x) (degreeRim H (marked H R) x)
  have possum : 0 < (us.map f).sum := hpos.trans_le upper
  have good : ∃ x ∈ us, 0 < f x := by
    by_contra! h
    have h0 := sum_nonpositive us f h
    omega
  obtain ⟨x,hx,pos⟩ := good
  have inner := (rem_interior G hG.planar hr x).mp ((hs x).mp (Hypermap.fband_of_mem hx))
  have de := rem_interior_degree G hG.planar hr x inner
  have rm := rem_rim G hG.planar hr x inner
  have l := degreeRim_length H (marked H R) x
  have he : appears (H.arity x) (degreeRim H (marked H R) x) = true := by
    apply localCheck _ _ (de ▸ md x.val) _ l pos
    by_contra! h
    exact (not_lt_of_ge pos.le) (largeCenter _ _ l h)
  rw [de,rm] at he
  have fm : marked G r = (fun x => if vertex G x ∈ C.ring then Degree.eightPlus else degreeClass (G.arity x)) := by
    funext d
    simp only [marked,band]
  rw [fm] at he
  exact ⟨x.val,(inside _).mpr inner,he⟩

end Recolor.Separation
