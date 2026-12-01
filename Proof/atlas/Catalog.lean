import Atlas
import atlas.Names
import certificates.Bridges

namespace Recolor.Catalog
open Promotion Promotion.Graph

abbrev Drawing.V (s : Drawing) := Fin (s.next-1+1)

def Drawing.graph (s : Drawing) : Graph s.V where
  adj := fun a b => a ≠ b ∧ s.edges.contains (edge a.val b.val) = true
  sym := by
    intro a b h
    refine ⟨Ne.symm h.1, ?_⟩
    simpa only [edge, Nat.min_comm b.val a.val, Nat.max_comm b.val a.val] using h.2
  irr := fun _ h => h.1 rfl

def atlas (spec : Nat × List Nat) : Atlas (build spec).graph where
  n := spec.1
  word := spec.2
  center := ⟨0, Nat.zero_lt_succ _⟩
  code := fun v => ((nameTable[Discharging.catalog.idxOf spec]?.getD [])[v.val]?).getD Key.hub
  inner := fun v => (build spec).inner.contains v.val

instance adjDec (s : Drawing) (a b : s.V) : Decidable (s.graph.adj a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ s.edges.contains (edge a.val b.val) = true))

instance closeDec (s : Drawing) (a b : s.V) : Decidable (s.graph.Close a b) := by
  unfold Graph.Close
  infer_instance

instance decExFin (p : Fin n → Prop) [d : DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff ((List.finRange n).any (fun x => decide (p x)) = true) (by simp [mem_finRange])

instance decAllFin (p : Fin n → Prop) [d : DecidablePred p] : Decidable (∀ i, p i) :=
  decidable_of_iff ((List.finRange n).all (fun x => decide (p x)) = true) (by simp [mem_finRange])

instance consecutiveDec {A : Graph V} (K : Atlas A) (a b : V) : Decidable (K.consecutive a b) := by
  unfold Atlas.consecutive
  infer_instance

instance radialDec {A : Graph V} (K : Atlas A) (a b : V) : Decidable (K.radial a b) := by
  unfold Atlas.radial
  infer_instance

end Recolor.Catalog
