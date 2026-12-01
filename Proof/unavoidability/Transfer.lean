import unavoidability.ChartCuts

open FourColor Equiv Equiv.Perm
open Recolor.Discharging
namespace Recolor.Separation
variable {D : Type} [Finite D] [DecidableEq D] (G : Hypermap D)
variable {r : List D} (plan : G.Planar) (hr : G.Scycle G.Rlink r)

local notation "H" => Hypermap.snipRem G r plan hr
local notation "R" => G.sniprRing r
local notation "A" => {x : D // ¬ G.DiskE r x}

theorem rem_band (v : A) : (H).Fband R v ↔ G.Fband r v.val := by
  have P := Hypermap.snip_patch plan hr
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u.val, (Hypermap.mem_sniprRing.mp hu), (P.cface_hr_iff v u).mp h⟩
  · rintro ⟨x,hx,h⟩
    let u : A := ⟨x,fun hh => hh.2 hx⟩
    exact ⟨u, Hypermap.mem_sniprRing.mpr hx, (P.cface_hr_iff v u).mpr h⟩

theorem rem_interior (v : A) : ¬(H).Fband R v ↔ G.DiskFC r v.val := by
  rw [rem_band G plan hr]
  exact ⟨fun h => ⟨fun hn => v.property ⟨hn, fun hm => h (Hypermap.fband_of_mem hm)⟩,h⟩, fun h => h.2⟩

theorem rem_interior_power (v : A) (hv : G.DiskFC r v.val) (i : Nat) :
    (((H).face ^ i) v).val = (G.face ^ i) v.val ∧ G.DiskFC r (((H).face ^ i) v).val := by
  induction i with
  | zero => exact ⟨rfl,hv⟩
  | succ i ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
    let d := ((H).face ^ i) v
    have hstep := Hypermap.diskFC_faceStep ih.2
    have hn : G.node (G.face d.val) ∉ r := fun h => hstep.1 (Hypermap.diskN_node_iff.mp (Hypermap.diskN_of_mem h))
    have hface : ((H).face d).val = G.face d.val := Hypermap.sniprFace_of_not_mem hn
    change ((H).face d).val = _ ∧ _
    rw [hface]
    exact ⟨congrArg G.face ih.1,hstep⟩

theorem rem_interior_degree (v : A) (hv : G.DiskFC r v.val) : (H).arity v = G.arity v.val := by
  have eqv (i : Nat) : Function.IsPeriodicPt (H).face i v ↔ Function.IsPeriodicPt G.face i v.val := by
    change (H).face^[i] v = v ↔ G.face^[i] v.val = v.val
    rw [Perm.iterate_eq_pow, Perm.iterate_eq_pow]
    exact ⟨fun h => (rem_interior_power G plan hr v hv i).1.symm.trans (congrArg Subtype.val h),
      fun h => Subtype.ext ((rem_interior_power G plan hr v hv i).1.trans h)⟩
  exact Nat.dvd_antisymm ((eqv _).mpr (Function.isPeriodicPt_minimalPeriod G.face v.val)).minimalPeriod_dvd
    ((eqv _).mp (Function.isPeriodicPt_minimalPeriod (H).face v)).minimalPeriod_dvd

theorem rem_rim (v : A) (hv : G.DiskFC r v.val) :
    degreeRim H (marked H R) v = degreeRim G (marked G r) v.val := by
  apply List.ext_getElem
  · rw [degreeRim_length,degreeRim_length,rem_interior_degree G plan hr _ hv]
  · intro i _ _
    simp only [degreeRim, orbitList,List.getElem_map,List.getElem_range]
    let w := ((H).face ^ i) v
    let d := (H).edge w
    have he : d.val = G.edge ((G.face ^ i) v.val) := congrArg G.edge (rem_interior_power G plan hr v hv i).1
    change marked H R d = marked G r (G.edge ((G.face ^ i) v.val))
    rw [← he]
    by_cases hb : (H).Fband R d
    · simp [marked,hb,(rem_band G plan hr _).mp hb]
    · have hb' : ¬G.Fband r d.val := fun h => hb ((rem_band G plan hr _).mpr h)
      simp [marked,hb,hb', rem_interior_degree G plan hr d ((rem_interior G plan hr d).mp hb)]

theorem rem_simple : (H).Simple R := by
  change (R).Pairwise (fun a b => ¬ (H).CFace a b)
  have P := Hypermap.snip_patch plan hr
  have hs : ((R).map (G.snipr r)).Pairwise (fun a b => ¬ G.CFace a b) := by
    rw [Hypermap.map_sniprRing]
    exact (Hypermap.simple_reverse.mpr hr.simple)
  rw [List.pairwise_map] at hs
  apply List.Pairwise.imp _ hs
  intro a b hn heq
  exact hn ((P.cface_hr_iff a b).mp heq)

theorem rem_geometry (hp : G.Plain) (hc : G.Cubic) (hconn : G.Connected) (hrne : r ≠ []) :
    (H).UcyclePlainQuasicubicConnected R := by
  have P := Hypermap.snip_patch plan hr
  refine ⟨⟨⟨(P.plain_patch.mp hp).2, (P.cubic_patch.mp hc).2⟩,
    Hypermap.isCyclicChain_sniprRing plan hr, Hypermap.nodup_sniprRing hr⟩, ?_⟩
  exact P.connected_r hconn ⟨r.head hrne,fun h => h.2 (List.head_mem hrne)⟩

end Recolor.Separation
