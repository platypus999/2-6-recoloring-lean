import certificates.Construction

/-! Each patch contains an edge whose contraction has exactly the two facial
common neighbors. Both endpoints lie in the inner set, where the host star is
complete. The temporary global labels are the ones from Definition 16. -/
namespace Recolor.Catalog

def commonLabels (s : Drawing) (u v : Nat) : List Nat :=
  (List.range s.next).filter fun w => s.edges.contains (edge u w) && s.edges.contains (edge v w)

def hasSafeEdge (s : Drawing) : Bool :=
  s.inner.any fun u => s.inner.any fun v =>
    s.edges.contains (edge u v) && (commonLabels s u v).length == 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safeEdges : Discharging.catalog.all (fun spec => hasSafeEdge (build spec)) = true := by
  decide +kernel

theorem safeEdge (spec) (mem : spec ∈ Discharging.catalog) :
    ∃ u ∈ (build spec).inner, ∃ v ∈ (build spec).inner,
      edge u v ∈ (build spec).edges ∧ (commonLabels (build spec) u v).length = 2 := by
  have h := List.all_eq_true.mp safeEdges spec mem
  simpa only [hasSafeEdge,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] using h

end Recolor.Catalog
