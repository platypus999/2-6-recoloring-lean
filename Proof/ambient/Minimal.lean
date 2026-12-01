import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

namespace Recolor.Separation

variable {V : Type} {adj : V → V → Prop}

/-- Connectivity by walks using only vertices in S. -/
def SideConnected (adj : V → V → Prop) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) x y

/-- Both sides of an oriented separating cycle. The ring is kept in cyclic
order so that the selected cut remains available to the discharging theorem. -/
structure Cut (adj : V → V → Prop) where
  ring : List V
  inner : Set V
  outer : Set V
  nodup : ring.Nodup
  range : 3 ≤ ring.length ∧ ring.length ≤ 5
  cycle : ∀ i : Fin ring.length, adj (ring.get i)
    (ring.get ⟨(i.val+1)%ring.length, Nat.mod_lt _ (by omega)⟩)
  chordless : ∀ (i j : Fin ring.length), adj ring[i.val] ring[j.val] →
    (i.val+1)%ring.length = j.val ∨ (j.val+1)%ring.length = i.val
  parts : ∀ x, (x ∈ inner ∨ x ∈ outer) ↔ x ∉ ring
  disjoint : Disjoint inner outer
  separated : ∀ {x y}, x ∈ inner → y ∈ outer → ¬ adj x y
  touchesInner : ∀ x ∈ ring, ∃ y ∈ inner, adj x y
  touchesOuter : ∀ x ∈ ring, ∃ y ∈ outer, adj x y
  connectedInner : SideConnected adj inner
  connectedOuter : SideConnected adj outer

namespace Cut
variable (C : Cut adj)

def reverse (sym : ∀ {u v}, adj u v → adj v u) : Cut adj where
  ring := C.ring
  inner := C.outer
  outer := C.inner
  nodup := C.nodup
  range := C.range
  cycle := C.cycle
  chordless := C.chordless
  parts := fun x => or_comm.trans (C.parts x)
  disjoint := C.disjoint.symm
  separated := fun hi ho e => C.separated ho hi (sym e)
  touchesInner := C.touchesOuter
  touchesOuter := C.touchesInner
  connectedInner := C.connectedOuter
  connectedOuter := C.connectedInner

def closed (x : V) : Prop := x ∈ C.inner ∨ x ∈ C.ring

theorem closed_iff {x : V} : C.closed x ↔ x ∉ C.outer := by
  constructor
  · rintro (hi | hr) ho
    · exact Set.disjoint_left.mp C.disjoint hi ho
    · exact ((C.parts x).mp (.inr ho)) hr
  · intro h
    by_cases hr : x ∈ C.ring
    · exact .inr hr
    · exact .inl (((C.parts x).mpr hr).resolve_right h)

theorem closure_of_neighbor {x y : V} (hx : x ∈ C.inner) (e : x = y ∨ adj x y) : C.closed y := by
  rcases e with rfl | e
  · exact .inl hx
  · exact C.closed_iff.mpr (fun ho => C.separated hx ho e)

/-- Both sides of a separating pentagon have at least two vertices. -/
def Bad : Prop := C.inner.Nonempty ∧ C.outer.Nonempty ∧
  (C.ring.length = 5 → 2 ≤ C.inner.ncard ∧ 2 ≤ C.outer.ncard)

theorem reverse_bad (sym : ∀ {u v}, adj u v → adj v u) (b : C.Bad) : (C.reverse sym).Bad :=
  ⟨b.2.1, b.1, fun e => ⟨(b.2.2 e).2, (b.2.2 e).1⟩⟩

theorem connected_on_one_side (sym : ∀ {u v}, adj u v → adj v u) {W : Set V}
    (conn : SideConnected adj W) (nonempty : W.Nonempty) (off : ∀ w ∈ W, w ∉ C.ring) :
    W ⊆ C.inner ∨ W ⊆ C.outer := by
  obtain ⟨w, hw⟩ := nonempty
  have keep {S T : Set V}
      (split : ∀ v ∈ W, v ∈ S ∨ v ∈ T)
      (sep : ∀ {u v}, u ∈ S → v ∈ T → ¬ adj u v) (start : w ∈ S) : W ⊆ S := by
    intro v hv
    have reach := conn w hw v hv
    induction reach with
    | refl => exact start
    | tail _ step ih => exact (split _ step.2.1).resolve_right (fun ht => sep (ih step.1) ht step.2.2)
  have split := fun v hv => (C.parts v).mpr (off v hv)
  rcases split w hw with left | right
  · exact .inl (keep split C.separated left)
  · exact .inr (keep (fun v h => (split v h).symm) (fun hu hv e => C.separated hv hu (sym e)) right)

/-- A second cut in the closed disk meeting its interior has one side strictly
inside the old interior. This proves the nesting used in Appendix C.3. -/
theorem smaller_side_with_outer (D : Cut adj) (sym : ∀ {u v}, adj u v → adj v u) (old : C.outer.Nonempty)
    (contained : ∀ v ∈ D.ring, C.closed v) (meets : ∃ v ∈ D.ring, v ∈ C.inner) :
    (D.inner ⊂ C.inner ∧ C.outer ⊆ D.outer) ∨ (D.outer ⊂ C.inner ∧ C.outer ⊆ D.inner) := by
  have avoid : ∀ v ∈ C.outer, v ∉ D.ring := fun v hv hr => (C.closed_iff.mp (contained v hr)) hv
  have side {I O : Set V} (allout : C.outer ⊆ O) (apart : Disjoint I O)
      (sep : ∀ ⦃u v⦄, u ∈ I → v ∈ O → ¬ adj u v)
      (off : ∀ v ∈ I, v ∉ D.ring) : I ⊂ C.inner := by
    have sub : I ⊆ C.inner := by
      intro v hv
      have nv : v ∉ C.outer := fun h => Set.disjoint_left.mp apart hv (allout h)
      rcases C.closed_iff.mpr nv with hi | hr
      · exact hi
      · obtain ⟨w,hw,e⟩ := C.touchesOuter v hr
        exact False.elim (sep hv (allout hw) e)
    refine ⟨sub, ?_⟩
    obtain ⟨v, hr, hi⟩ := meets
    exact fun rev => off v (rev hi) hr
  rcases D.connected_on_one_side sym C.connectedOuter old avoid with oi | oo
  · exact .inr ⟨side oi D.disjoint.symm (fun {_ _} hu hv e => D.separated hv hu (sym e))
      (fun v h => (D.parts v).mp (.inr h)), oi⟩
  · exact .inl ⟨side oo D.disjoint (fun {_ _} hu hv => D.separated hu hv) (fun v h => (D.parts v).mp (.inl h)), oo⟩

theorem exists_minimal [Finite V] (has : ∃ D : Cut adj, D.Bad) :
    ∃ C : Cut adj, C.Bad ∧ ∀ D : Cut adj, D.Bad → C.inner.ncard ≤ D.inner.ncard := by
  classical
  have hex : ∃ n : Nat, ∃ D : Cut adj, D.Bad ∧ D.inner.ncard = n := by
    obtain ⟨D, h⟩ := has
    exact ⟨_, D, h, rfl⟩
  obtain ⟨C, h, hc⟩ := Nat.find_spec hex
  exact ⟨C, h, fun D hD => hc ▸ Nat.find_min' hex ⟨D, hD, rfl⟩⟩

theorem no_nested_bad [Finite V] (sym : ∀ {u v}, adj u v → adj v u) (bad : C.Bad)
    (min : ∀ D : Cut adj, D.Bad → C.inner.ncard ≤ D.inner.ncard)
    (D : Cut adj) (contained : ∀ v ∈ D.ring, C.closed v) (meets : ∃ v ∈ D.ring, v ∈ C.inner) :
    ¬ D.Bad := by
  intro b
  rcases C.smaller_side_with_outer D sym bad.2.1 contained meets with ⟨inner,_⟩ | ⟨outer,_⟩
  · exact (Nat.not_lt_of_ge (min D b)) (Set.ncard_lt_ncard inner)
  · exact (Nat.not_lt_of_ge (min (D.reverse sym) (D.reverse_bad sym b))) (Set.ncard_lt_ncard outer)

end Cut
end Recolor.Separation
