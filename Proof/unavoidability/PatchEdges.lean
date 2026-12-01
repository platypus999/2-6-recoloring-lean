import unavoidability.LowEdges
import certificates.SafeEdges
import atlas.Catalog

namespace Recolor.Separation
open Promotion Promotion.Graph Catalog
variable {V : Type} [Finite V] (B : Graph V)

/-- Every concrete strong realization contains a contractible host edge whose
    two endpoints are the images of inner vertices. -/
theorem patch_safe_edge (spec : Nat × List Nat) (mem : spec ∈ Discharging.catalog)
    (f : (build spec).V → V) (inj : Function.Injective f)
    (induced : ∀ x y, B.adj (f x) (f y) ↔ (build spec).graph.adj x y)
    (stars : ∀ x, (atlas spec).inner x = true → ∀ w, B.adj (f x) w ↔
      ∃ y, (build spec).graph.adj x y ∧ f y = w) :
    ∃ u v : (build spec).V, (atlas spec).inner u = true ∧ (atlas spec).inner v = true ∧
      B.adj (f u) (f v) ∧ commonCard B.adj (f u) (f v) = 2 := by
  classical
  let s := build spec
  have valid := List.all_eq_true.mp catalog_wellFormed spec mem
  change wellFormed spec = true at valid
  simp only [wellFormed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
  have ibound (w : Nat) (hw : w ∈ s.inner) : w < s.next :=
    valid.1.1.1.1.2 w (List.mem_append_left _ hw)
  have nobad (a b : Nat) (h : edge a b ∈ s.edges) : a ≠ b := by
    intro hc
    subst b
    have strict := (valid.1.1.1.2 _ h).1
    simpa [edge] using strict
  obtain ⟨u,hu,v,hv,uv,count⟩ := safeEdge spec mem
  change u ∈ s.inner at hu
  change v ∈ s.inner at hv
  have pos := ibound u hu
  have len : s.next-1+1 = s.next := by omega
  let label (i : Nat) (hi : i < s.next) : s.V := ⟨i, len ▸ hi⟩
  let U := label u (ibound _ hu)
  let W := label v (ibound _ hv)
  have iU : (atlas spec).inner U = true := List.contains_iff_mem.mpr hu
  have iW : (atlas spec).inner W = true := List.contains_iff_mem.mpr hv
  have edgeI {i j : s.V} : s.graph.adj i j ↔ edge i.val j.val ∈ s.edges := by
    refine ⟨fun h => List.contains_iff_mem.mp h.2, fun h => ⟨?_,List.contains_iff_mem.mpr h⟩⟩
    exact fun eq => nobad _ _ h (congrArg Fin.val eq)
  have pair (z : Nat) : z ∈ commonLabels s u v ↔ z < s.next ∧ edge u z ∈ s.edges ∧ edge v z ∈ s.edges := by
    simp [commonLabels]
  obtain ⟨a,b,he⟩ := List.length_eq_two.mp count
  change commonLabels s u v = [a,b] at he
  have nd : (commonLabels s u v).Nodup := List.Nodup.filter _ List.nodup_range
  rw [he] at nd
  have ab : a ≠ b := by simpa using nd
  have ha := (pair a).mp (he ▸ List.mem_cons_self)
  have hb := (pair b).mp (he ▸ (by simp))
  let A := label a ha.1
  let A' := label b hb.1
  refine ⟨U,W,iU,iW,(induced U W).mpr (edgeI.mpr uv),?_⟩
  apply commonCard_pair (a := f A) (b := f A') (fun eq => ab (congrArg Fin.val (inj eq)))
  · exact ⟨(induced U A).mpr (edgeI.mpr ha.2.1), (induced W A).mpr (edgeI.mpr ha.2.2)⟩
  · exact ⟨(induced U A').mpr (edgeI.mpr hb.2.1), (induced W A').mpr (edgeI.mpr hb.2.2)⟩
  · intro w uw vw
    obtain ⟨y,uy,rfl⟩ := (stars U iU w).mp uw
    have hy := (pair y.val).mpr ⟨(show y.val < s.next from (show y.val < s.next-1+1 from y.isLt).trans_le len.le),edgeI.mp uy,edgeI.mp ((induced W y).mp vw)⟩
    rw [he] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    exact hy.elim (fun h => .inl (congrArg f (Fin.ext h))) (fun h => .inr (congrArg f (Fin.ext h)))

end Recolor.Separation
