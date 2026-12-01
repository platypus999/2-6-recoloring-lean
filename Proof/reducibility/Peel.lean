import reducibility.Five

/-! Lifting an inner reachability proof through a block of degree-five vertices.
The recursive call may forbid some swaps: a path on the remaining vertices has
to lift through every block removed before it. -/
namespace Recolor.Peel
variable {S Y R X : Type}

def Descend (P : Patch X R) (M : X → X → Prop) (ρ : R → Color) (a b : X → Color) : Prop :=
  Move M a b ∧
  (∀ x y, P.inner x y → b x = b y → a x = a y) ∧
  (∀ x r, P.cross x r → b x = ρ r → a x = ρ r)

def Root (P : Patch X R) (M : X → X → Prop) (ρ : R → Color) : Prop :=
  ∃ b, P.Phi ρ b ∧ ∀ a, Path (Descend P M ρ) a b

theorem root_mono {P : Patch X R} {M N : X → X → Prop} {ρ : R → Color}
    (incl : ∀ x y, M x y → N x y) (h : Root P M ρ) : Root P N ρ := by
  obtain ⟨root, ok, reach⟩ := h
  refine ⟨root,ok, fun a => (reach a).mono ?_⟩
  intro a b step
  refine ⟨?_,step.2⟩
  cases step.1 with
  | one x ne same => exact .one x ne same
  | swap x y e ne l r same => exact .swap x y (incl x y e) ne l r same

def restrictRight (P : Patch (S ⊕ Y) R) : Patch Y R where
  inner := fun x y => P.inner (.inr x) (.inr y)
  cross := fun x r => P.cross (.inr x) r
  ring := P.ring

def fiber (P : Patch (S ⊕ Y) R) : Patch S (Y ⊕ R) where
  inner := fun s t => P.inner (.inl s) (.inl t)
  cross := fun s v => match v with
    | .inl y => P.inner (.inl s) (.inr y) ∨ P.inner (.inr y) (.inl s)
    | .inr r => P.cross (.inl s) r
  ring := fun _ _ => False

def join (a : S → Color) (e : Y → Color) : S ⊕ Y → Color := Sum.elim a e

abbrev FiberGood (P : Patch (S ⊕ Y) R) (ρ : R → Color) (e : Y → Color) (a : S → Color) :=
  (fiber P).Phi (join e ρ) a

theorem wholeGood {P : Patch (S ⊕ Y) R} {ρ : R → Color} {e : Y → Color} {a : S → Color}
    (hl : FiberGood P ρ e a) (hr : (restrictRight P).Phi ρ e) : P.Phi ρ (join a e) := by
  constructor
  · intro s t ed
    cases s with
    | inl s => cases t with
      | inl t => exact hl.1 s t ed
      | inr t => exact hl.2 s (.inl t) (.inl ed)
    | inr s => cases t with
      | inl t => exact Ne.symm (hl.2 t (.inl s) (.inr ed))
      | inr t => exact hr.1 s t ed
  · intro s r ed
    cases s with
    | inl s => exact hl.2 s (.inr r) ed
    | inr s => exact hr.2 s r ed

private theorem moveLeft {M : (S ⊕ Y) → (S ⊕ Y) → Prop}
    {L : S → S → Prop} (inc : ∀ x y, L x y → M (.inl x) (.inl y))
    {a b : S → Color} (e : Y → Color) (h : Move L a b) :
    Move M (join a e) (join b e) := by
  cases h with
  | one x ne same =>
    refine .one (.inl x) ne ?_
    intro v hv
    cases v with
    | inl s => exact same s (fun eq => hv (eq ▸ rfl))
    | inr _ => rfl
  | swap x y ed ne l r same =>
    refine .swap (.inl x) (.inl y) (inc x y ed) ne l r ?_
    intro v hx hy
    cases v with
    | inl s => exact same s (fun eq => hx (eq ▸ rfl)) (fun eq => hy (eq ▸ rfl))
    | inr _ => rfl

theorem moveRight {M : (S ⊕ Y) → (S ⊕ Y) → Prop} {N : Y → Y → Prop}
    (inc : ∀ x y, N x y → M (.inr x) (.inr y))
    (a : S → Color) {e f : Y → Color} (h : Move N e f) :
    Move M (join a e) (join a f) := by
  cases h with
  | one x ne same =>
    refine .one (.inr x) ne ?_
    intro v hv
    cases v with
    | inl _ => rfl
    | inr y => exact same y (fun eq => hv (eq ▸ rfl))
  | swap x y ed ne l r same =>
    refine .swap (.inr x) (.inr y) (inc x y ed) ne l r ?_
    intro v hx hy
    cases v with
    | inl _ => rfl
    | inr z => exact same z (fun eq => hx (eq ▸ rfl)) (fun eq => hy (eq ▸ rfl))

private theorem descendLeft {P : Patch (S ⊕ Y) R} {M : (S ⊕ Y) → (S ⊕ Y) → Prop}
    {L : S → S → Prop} (inc : ∀ x y, L x y → M (.inl x) (.inl y))
    (ρ : R → Color) (e : Y → Color) {a b : S → Color}
    (h : Descend (fiber P) L (join e ρ) a b) : Descend P M ρ (join a e) (join b e) := by
  refine ⟨moveLeft inc e h.1, ?_, ?_⟩
  · intro s t ed eq
    cases s with
    | inl s => cases t with
      | inl t => exact h.2.1 s t ed eq
      | inr t => exact h.2.2 s (.inl t) (.inl ed) eq
    | inr s => cases t with
      | inl t => exact (h.2.2 t (.inl s) (.inr ed) eq.symm).symm
      | inr t => exact eq
  · intro s r ed eq
    cases s with
    | inl s => exact h.2.2 s (.inr r) ed eq
    | inr s => exact eq

private theorem properDown {P : Patch S Y} {ρ : Y → Color} {a b : S → Color}
    (h : P.ProperStep ρ a b) : P.Down ρ a b :=
  ⟨h.2.1, fun s t ed eq => False.elim (h.2.2.1 s t ed eq),
   fun s r ed eq => False.elim (h.2.2.2 s r ed eq)⟩

private theorem descendBoth {P : Patch (S ⊕ Y) R}
    {M : (S ⊕ Y) → (S ⊕ Y) → Prop} {N : Y → Y → Prop}
    {ρ : R → Color} {e f : Y → Color} {a b : S → Color} (hr : Descend (restrictRight P) N ρ e f)
    (bGood : FiberGood P ρ f b) (move : Move M (join a e) (join b f)) :
    Descend P M ρ (join a e) (join b f) := by
  refine ⟨move, ?_, ?_⟩
  · intro s t ed eq
    cases s with
    | inl s => cases t with
      | inl t => exact False.elim (bGood.1 s t ed eq)
      | inr t => exact False.elim (bGood.2 s (.inl t) (.inl ed) eq)
    | inr s => cases t with
      | inl t => exact False.elim (bGood.2 t (.inl s) (.inr ed) eq.symm)
      | inr t => exact hr.2.1 s t ed eq
  · intro s r ed eq
    cases s with
    | inl s => exact False.elim (bGood.2 s (.inr r) ed eq)
    | inr s => exact hr.2.2 s r ed eq

/-- A common low coloring or a simultaneous exchange with one low vertex. -/
def Lifts (P : Patch (S ⊕ Y) R) (M : (S ⊕ Y) → (S ⊕ Y) → Prop) (N : Y → Y → Prop) : Prop :=
  ∀ ρ e f, Move N e f → ∃ a b, FiberGood P ρ e a ∧ FiberGood P ρ f b ∧
    Move M (join a e) (join b f)

theorem peel_of_paths {P : Patch (S ⊕ Y) R} {M : (S ⊕ Y) → (S ⊕ Y) → Prop} {N : Y → Y → Prop}
    {L : S → S → Prop}
    (repairL : ∀ g a, ∃ b, (fiber P).Phi g b ∧ Path (Descend (fiber P) L g) a b)
    (connectL : ∀ g a b, (fiber P).Phi g a → (fiber P).Phi g b → Path (Descend (fiber P) L g) a b)
    (lowSwaps : ∀ x y, L x y → M (.inl x) (.inl y))
    (buffers : Lifts P M N) (ρ : R → Color) (rest : Root (restrictRight P) N ρ) : Root P M ρ := by
  obtain ⟨e0, g0, reach⟩ := rest
  obtain ⟨a0, ga0, _⟩ := repairL (join e0 ρ) (fun _ => 0)
  refine ⟨join a0 e0, wholeGood ga0 g0, ?_⟩
  intro start
  let a := fun s => start (.inl s)
  let e := fun y => start (.inr y)
  have eta : start = join a e := by funext v; cases v <;> rfl
  rw [eta]
  obtain ⟨a', ga', repair⟩ := repairL (join e ρ) a
  apply (repair.map (fun b => join b e) (descendLeft lowSwaps ρ e)).trans
  suffices lifted : ∀ f g, Path (Descend (restrictRight P) N ρ) f g → ∀ a b,
      FiberGood P ρ f a → FiberGood P ρ g b → Path (Descend P M ρ) (join a f) (join b g) by
    exact lifted e e0 (reach e) a' a0 ga' ga0
  intro f g path
  induction path with
  | nil f =>
    intro a b ha hb
    exact (connectL _ _ _ ha hb).map (fun t => join t f) (descendLeft lowSwaps ρ f)
  | @cons f next g step _ ih =>
    intro a b ha hb
    obtain ⟨t, u, gt, gu, mv⟩ := buffers ρ f next step.1
    have pre := (connectL _ _ _ ha gt).map (fun z => join z f) (descendLeft lowSwaps ρ f)
    exact pre.trans (.cons (descendBoth step gu mv) (ih u b gu hb))

theorem descend_preserves {P : Patch X R} {M : X → X → Prop} {ρ : R → Color} {a b : X → Color}
    (h : Descend P M ρ a b) (g : P.Phi ρ a) : P.Phi ρ b :=
  ⟨fun x y e eq => g.1 x y e (h.2.1 x y e eq), fun x r e eq => g.2 x r e (h.2.2 x r e eq)⟩

theorem reverse_good {P : Patch X R} {M : X → X → Prop} {ρ : R → Color} {a b : X → Color}
    (path : Path (Descend P M ρ) a b) (g : P.Phi ρ a) : Path (Descend P M ρ) b a := by
  induction path with
  | nil => exact .nil _
  | cons h _ ih =>
    apply (ih (descend_preserves h g)).trans
    exact .single ⟨h.1.symm, fun x y e eq => False.elim (g.1 x y e eq),
        fun x r e eq => False.elim (g.2 x r e eq)⟩

theorem peel_of_root {P : Patch (S ⊕ Y) R} {M : (S ⊕ Y) → (S ⊕ Y) → Prop} {N : Y → Y → Prop}
    {L : S → S → Prop}
    (low : ∀ g, Root (fiber P) L g) (lowSwaps : ∀ x y, L x y → M (.inl x) (.inl y))
    (buffers : Lifts P M N) (ρ : R → Color) (rest : Root (restrictRight P) N ρ) : Root P M ρ := by
  apply peel_of_paths (L := L) _ _ lowSwaps buffers ρ rest
  · intro g a
    obtain ⟨root, h, all⟩ := low g
    exact ⟨root, h, all a⟩
  · intro g a b ha hb
    obtain ⟨_, _, all⟩ := low g
    exact (all a).trans (reverse_good (all b) hb)

theorem peel {P : Patch (S ⊕ Y) R} {M : (S ⊕ Y) → (S ⊕ Y) → Prop} {N : Y → Y → Prop}
    (H : (fiber P).FiveBound) (lowSwaps : ∀ x y, (fiber P).inner x y → M (.inl x) (.inl y))
    (buffers : Lifts P M N) (ρ : R → Color) (rest : Root (restrictRight P) N ρ) : Root P M ρ :=
  peel_of_paths (H.repair (fiber P)) (fun _ _ _ ha hb =>
    (H.connect (fiber P) ha hb).mono (fun h => properDown h)) lowSwaps buffers ρ rest

end Recolor.Peel
