import Lifting
import reducibility.Five

namespace Recolor
variable {R : Type}

/-- Deleting a vertex leaves a one-vertex patch. The list lists its neighbors,
and the original edges between them govern swaps on the ring. -/
def vertexPatch (ns : List R) (edge : R → R → Prop) : Patch Unit R where
  inner := fun _ _ => False
  cross := fun _ r => r ∈ ns
  ring := edge

/-- A restricted move can introduce at most one new color on a fixed
neighborhood, even when both swapped vertices belong to the neighborhood. -/
theorem one_extra (ns : List R) {edge : R → R → Prop} {f g : R → Color}
    (m : Move edge f g) : ∃ c, ∀ r ∈ ns, g r ∈ c :: ns.map f := by
  classical
  have old {r : R} (hr : r ∈ ns) {c : Color} : f r ∈ c :: ns.map f :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  cases m with
  | one x _ same =>
    refine ⟨g x, fun r hr => ?_⟩
    by_cases e : r = x
    · subst r; exact .head _
    · rw [same r e]; exact old hr
  | swap x y _ _ left right same =>
    by_cases hx : x ∈ ns
    · refine ⟨f y, fun r hr => ?_⟩
      by_cases i : r = x
      · subst r; rw [left]; exact .head _
      by_cases j : r = y
      · subst r; rw [right]; exact old hx
      rw [same r i j]; exact old hr
    · refine ⟨f x, fun r hr => ?_⟩
      by_cases j : r = y
      · subst r; rw [right]; exact .head _
      have i : r ≠ x := fun e => hx (e ▸ hr)
      rw [same r i j]; exact old hr

theorem lowDegree_reducible (ns : List R) (edge : R → R → Prop) (degree : ns.length ≤ 4) :
    (vertexPatch ns edge).Reducible := by
  let P := vertexPatch ns edge
  let bounds : P.FiveBound := {
    vertices := [()]
    covers := fun x => by cases x; simp
    neighbors := fun _ => ns.map Sum.inr
    contains := by
      intro _ z hz
      cases z with
      | inl x => exact hz.elim False.elim False.elim
      | inr r => exact List.mem_map.mpr ⟨r, hz, rfl⟩
    degree := fun _ => by simp; omega
    loopless := fun _ e => e }
  apply bounds.reducible P
  intro f g m
  obtain ⟨extra, covers⟩ := one_extra ns m
  obtain ⟨c, miss⟩ := Patch.missing (extra :: ns.map f) (by simp; omega)
  refine ⟨fun _ => c, ⟨fun _ _ e => False.elim e, ?_⟩, ⟨fun _ _ e => False.elim e, ?_⟩⟩
  · intro _ r hr equal
    change c = f r at equal
    apply miss
    rw [equal]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · intro _ r hr equal
    change c = g r at equal
    exact miss (equal.symm ▸ covers r hr)

end Recolor
