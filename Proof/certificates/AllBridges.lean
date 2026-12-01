import certificates.Bridges

namespace Recolor.Catalog

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem allBridges_checked : Discharging.catalog.all (fun spec => bridgeCheck (build spec)) = true := by
  decide +kernel

theorem allBridges (spec : Nat × List Nat) (h : spec ∈ Discharging.catalog) :
    ∀ ρ σ, Move (build spec).patch.ring ρ σ →
      ∃ a, (build spec).patch.Phi ρ a ∧ (build spec).patch.Phi σ a :=
  bridge_of_check (List.all_eq_true.mp allBridges_checked spec h)

#print axioms allBridges

end Recolor.Catalog
