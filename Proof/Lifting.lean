import Moves

/-! Lifting a path after deleting the inner vertices of a strongly appearing
configuration (Lemma 23). The vertex partition gives names to the three disjoint
sets. The original graph may omit any of the edges added by triangulation. -/
namespace Recolor

abbrev Exterior (R O : Type) := Sum R O
abbrev Whole (X R O : Type) := Sum X (Exterior R O)

def join {X E : Type} (a : X → Color) (f : E → Color) : Sum X E → Color :=
  Sum.elim a f

def boundary {R O : Type} (f : Exterior R O → Color) : R → Color :=
  fun r => f (.inl r)

/-- Edges of the original graph in inner, inner-to-ring and exterior parts.
The degree requirement at every inner vertex excludes edges from it to O. -/
structure Frame (X R O : Type) where
  inner : X → X → Prop
  cross : X → R → Prop
  outer : Exterior R O → Exterior R O → Prop

namespace Frame
variable {X R O : Type} (G : Frame X R O) (P : Patch X R)

def between (x : X) : Exterior R O → Prop
  | .inl r => G.cross x r
  | .inr _ => False

def adj : Whole X R O → Whole X R O → Prop
  | .inr e, .inr f => G.outer e f
  | .inl x, .inl y => G.inner x y
  | .inl x, .inr e => G.between x e
  | .inr e, .inl x => G.between x e

structure InPatch : Prop where
  inner : ∀ x y, G.inner x y → P.inner x y ∨ P.inner y x
  cross : ∀ x r, G.cross x r → P.cross x r
  ring : ∀ r s, G.outer (.inl r) (.inl s) → P.ring r s ∨ P.ring s r

theorem join_proper_iff {f : Exterior R O → Color} {a : X → Color} :
    Proper G.adj (join a f) ↔ Proper G.outer f ∧ Proper G.inner a ∧
      ∀ x r, G.cross x r → a x ≠ f (.inl r) := by
  constructor
  · intro h
    exact ⟨fun x y => h (.inr x) (.inr y), fun x y => h (.inl x) (.inl y),
      fun x r => h (.inl x) (.inr (.inl r))⟩
  · rintro ⟨ext, int, cross⟩ u v e
    cases u with
    | inl x =>
      cases v with
      | inl y => exact int x y e
      | inr s => cases s with
        | inl r => exact cross x r e
        | inr _ => exact False.elim e
    | inr s =>
      cases v with
      | inl x => cases s with
        | inl r => exact Ne.symm (cross x r e)
        | inr _ => exact False.elim e
      | inr t => exact ext s t e

theorem proper_of_phi (h : G.InPatch P) {f : Exterior R O → Color}
    {a : X → Color} (ext : Proper G.outer f) (good : P.Phi (boundary f) a) :
    Proper G.adj (join a f) := by
  apply G.join_proper_iff.mpr
  refine ⟨ext, ?_, fun x r e => good.2 x r (h.cross x r e)⟩
  intro x y e
  cases h.inner x y e with
  | inl d => exact good.1 x y d
  | inr d => exact Ne.symm (good.1 y x d)

theorem proper_of_down (h : G.InPatch P) {f : Exterior R O → Color} {a b : X → Color}
    (ha : Proper G.adj (join a f)) (down : P.Down (boundary f) a b) :
    Proper G.adj (join b f) := by
  obtain ⟨outside, inside, cross⟩ := G.join_proper_iff.mp ha
  apply G.join_proper_iff.mpr
  refine ⟨outside, ?_, fun x r e eq => cross x r e (down.2.2 x r (h.cross x r e) eq)⟩
  intro x y e eq
  apply inside x y e
  cases h.inner x y e with
  | inl d => exact down.2.1 x y d eq
  | inr d => exact (down.2.1 y x d eq.symm).symm

private theorem within_left {E : Type} {a b : X → Color} (f : E → Color)
    (h : Within 2 a b) : Within 2 (join a f) (join b f) := by
  obtain ⟨s, len, same⟩ := h
  refine ⟨s.map Sum.inl, by simpa using len, ?_⟩
  intro v outside
  cases v with
  | inr => rfl
  | inl x =>
    exact same x (fun hx => outside (List.mem_map.mpr ⟨x,hx,rfl⟩))

private theorem within_right {E : Type} {f g : E → Color} (a : X → Color)
    (h : Within 2 f g) : Within 2 (join a f) (join a g) := by
  obtain ⟨s, len, same⟩ := h
  refine ⟨s.map Sum.inr, by simpa using len, ?_⟩
  intro v outside
  cases v with
  | inl => rfl
  | inr e => exact same e (fun he => outside (List.mem_map.mpr ⟨e,he,rfl⟩))

theorem restrict_to_ring (h : G.InPatch P) {f g : Exterior R O → Color}
    (m : Move G.outer f g) : boundary f = boundary g ∨ Move P.ring (boundary f) (boundary g) := by
  cases m with
  | one x diff same =>
    cases x with
    | inl r => exact .inr (.one r diff (fun s hs => same (.inl s) (by simpa using hs)))
    | inr o => exact .inl (funext (fun s => (same (.inl s) (by simp)).symm))
  | swap x y e diff left right same =>
    cases x with
    | inl r =>
      cases y with
      | inl s =>
        right
        have fixed := fun v (hr : v ≠ r) (hs : v ≠ s) =>
          same (.inl v) (by simpa using hr) (by simpa using hs)
        cases h.ring r s e with
        | inl edge => exact .swap r s edge diff left right fixed
        | inr edge =>
          exact .swap s r edge (Ne.symm diff) right left (fun v hs hr => fixed v hr hs)
      | inr o =>
        right
        exact .one r (fun eq => diff (eq.trans left)) (fun v hr =>
          same (.inl v) (by simpa using hr) (by simp))
    | inr o =>
      cases y with
      | inl s =>
        right
        exact .one s (fun eq => diff (eq.trans right).symm) (fun v hs =>
          same (.inl v) (by simp) (by simpa using hs))
      | inr p =>
        exact .inl (funext (fun v => (same (.inl v) (by simp) (by simp)).symm))

theorem lift_down (h : G.InPatch P) {f : Exterior R O → Color} {a b : X → Color}
    (p : Path (P.Down (boundary f)) a b) (ha : Proper G.adj (join a f)) :
    Path (GoodMove G.adj) (join a f) (join b f) := by
  induction p with
  | nil => exact .nil _
  | cons m _ ih =>
    have hb := G.proper_of_down P h ha m
    exact (restricted_of_within ha hb (within_left f m.1.within)).trans (ih hb)

theorem lift_fiber (h : G.InPatch P) (red : P.Reducible) {a b : X → Color}
    {f : Exterior R O → Color} (ha : Proper G.adj (join a f))
    (hb : Proper G.adj (join b f)) : Path (GoodMove G.adj) (join a f) (join b f) := by
  obtain ⟨u, hu, pu⟩ := red.repair (boundary f) a
  obtain ⟨v, hv, pv⟩ := red.repair (boundary f) b
  have ext := (G.join_proper_iff.mp ha).1
  have middle := (red.connected (boundary f)).2 u v hu hv
  have move : ∀ {x y}, P.ProperStep (boundary f) x y →
      Path (GoodMove G.adj) (join x f) (join y f) := by
    intro x y step
    exact restricted_of_within (G.proper_of_phi P h ext step.1)
      (G.proper_of_phi P h ext step.2.2) (within_left f step.2.1.within)
  exact (G.lift_down P h pu ha).trans ((middle.bindSteps (fun x => join x f) move).trans
    ((G.lift_down P h pv hb).reverse goodMove_symm))

/-- Appendix C.4, including zero-length exterior paths and endpoints that are
improper on edges of the triangulation absent from the original graph. -/
theorem lemma23 (h : G.InPatch P) (red : P.Reducible)
    {f g : Exterior R O → Color} (p : Path (GoodMove G.outer) f g) {a b : X → Color}
    (ha : Proper G.adj (join a f)) (hb : Proper G.adj (join b g)) :
    Path (GoodMove G.adj) (join a f) (join b g) := by
  induction p generalizing a with
  | nil => exact G.lift_fiber P h red ha hb
  | @cons f k g move _ ih =>
    have common : ∃ c, P.Phi (boundary f) c ∧ P.Phi (boundary k) c := by
      cases G.restrict_to_ring P h move.2.1 with
      | inl eq =>
        obtain ⟨u, hu⟩ := (red.connected (boundary f)).1
        exact ⟨u, hu, eq ▸ hu⟩
      | inr m => exact red.bridge _ _ m
    obtain ⟨c, hf, hk⟩ := common
    have cf := G.proper_of_phi P h move.1 hf
    have ck := G.proper_of_phi P h move.2.2 hk
    exact (G.lift_fiber P h red ha cf).trans
      ((restricted_of_within cf ck (within_right c move.2.1.within)).trans (ih ck hb))

end Frame
end Recolor
