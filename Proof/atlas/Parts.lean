import atlas.Catalog

namespace Recolor.Catalog

def Drawing.rawX (s : Drawing) (i : s.X) : s.V :=
  ⟨s.inner[i] % (s.next-1+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def Drawing.rawR (s : Drawing) (r : s.R) : s.V :=
  ⟨s.boundary[r] % (s.next-1+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Correspondence between the global vertex labels of a drawing and the two
index types used by the reducibility proof. -/
def Parts (q : Nat × List Nat) : Prop :=
  let s := build q
  (∀ i j, s.rawX i = s.rawX j → i = j) ∧
  (∀ r t, s.rawR r = s.rawR t → r = t) ∧
  (∀ i r, s.rawX i ≠ s.rawR r) ∧
  (∀ v, (∃ i, s.rawX i = v) ∨ (∃ r, s.rawR r = v)) ∧
  (∀ i, (atlas q).inner (s.rawX i) = true) ∧
  (∀ r, (atlas q).inner (s.rawR r) = false) ∧
  (∀ i j, s.graph.adj (s.rawX i) (s.rawX j) → s.patch.inner i j) ∧
  (∀ i r, s.graph.adj (s.rawX i) (s.rawR r) → s.patch.cross i r) ∧
  (∀ r t, s.graph.adj (s.rawR r) (s.rawR t) → s.patch.ring r t)

instance partsDec (q : Nat × List Nat) : Decidable (Parts q) := by
  unfold Parts Drawing.patch
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem parts_table : Discharging.catalog.all (fun s => decide (Parts s)) = true := by decide +kernel

theorem parts_of_mem {q} (h : q ∈ Discharging.catalog) : Parts q :=
  of_decide_eq_true (List.all_eq_true.mp parts_table q h)

end Recolor.Catalog
