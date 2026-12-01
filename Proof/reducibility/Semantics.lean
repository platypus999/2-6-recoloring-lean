import Std

/-! Local coloring and reachability semantics for Definition 15 of the submission.
Edge predicates may list an undirected edge in either orientation. Ring colors are
arbitrary, including colorings that create a monochromatic ring edge. -/
namespace Recolor

abbrev Color := Fin 6

/-- A finite sequence of steps, possibly empty. -/
inductive Path {V : Type} (E : V → V → Prop) : V → V → Prop where
  | nil (a : V) : Path E a a
  | cons {a b c} : E a b → Path E b c → Path E a c

namespace Path
variable {V W : Type} {E F : V → V → Prop} {a b c : V}

theorem single (h : E a b) : Path E a b := cons h (nil b)

theorem trans (p : Path E a b) (q : Path E b c) : Path E a c := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact cons h (ih q)

theorem map {E' : W → W → Prop} (f : V → W)
    (h : ∀ {x y}, E x y → E' (f x) (f y)) (p : Path E a b) :
    Path E' (f a) (f b) := by
  induction p with
  | nil => exact nil _
  | cons e _ ih => exact cons (h e) ih

theorem reverse (h : ∀ {x y}, E x y → F y x) (p : Path E a b) : Path F b a := by
  induction p with
  | nil => exact nil _
  | cons e _ ih => exact ih.trans (single (h e))

theorem mono (h : ∀ {x y}, E x y → F x y) (p : Path E a b) : Path F a b :=
  map id h p

end Path

/-- One single-vertex recoloring, or a swap between the ends of an edge.
The endpoint requirements exclude identity moves. -/
inductive Move {V : Type} (adj : V → V → Prop) (a b : V → Color) : Prop where
  | one (x : V) (changed : a x ≠ b x) (same : ∀ v, v ≠ x → b v = a v)
  | swap (x y : V) (edge : adj x y) (changed : a x ≠ a y)
      (left : b x = a y) (right : b y = a x)
      (same : ∀ v, v ≠ x → v ≠ y → b v = a v)

namespace Move
variable {V : Type} {adj : V → V → Prop} {a b : V → Color}

theorem symm (h : Move adj a b) : Move adj b a := by
  cases h with
  | one x ch same => exact .one x (Ne.symm ch) (fun v hv => (same v hv).symm)
  | swap x y e ch l r same =>
    exact .swap x y e (by rw [l, r]; exact Ne.symm ch) r.symm l.symm
      (fun v hx hy => (same v hx hy).symm)

theorem mapColors (f : Color → Color) (hf : ∀ {i j}, f i = f j → i = j)
    (h : Move adj a b) : Move adj (f ∘ a) (f ∘ b) := by
  cases h with
  | one x ch same =>
    exact .one x (fun he => ch (hf he)) (fun v hv => congrArg f (same v hv))
  | swap x y e ch l r same =>
    exact .swap x y e (fun he => ch (hf he)) (congrArg f l) (congrArg f r)
      (fun v hx hy => congrArg f (same v hx hy))

end Move

structure Patch (X R : Type) where
  inner : X → X → Prop
  cross : X → R → Prop
  ring : R → R → Prop

namespace Patch
variable {X R : Type} (P : Patch X R)

/-- A proper inner coloring obeying all constraints from the boundary. -/
def Phi (ρ : R → Color) (a : X → Color) : Prop :=
  (∀ x y, P.inner x y → a x ≠ a y) ∧
  (∀ x r, P.cross x r → a x ≠ ρ r)

/-- The induced (proper-coloring) graph G(ρ). -/
def ProperStep (ρ : R → Color) (a b : X → Color) : Prop :=
  P.Phi ρ a ∧ Move P.inner a b ∧ P.Phi ρ b

/-- The directed graph G*(ρ). A monochromatic edge in the target must already be
monochromatic in the source. Ring-ring edges agree automatically along a step. -/
def Down (ρ : R → Color) (a b : X → Color) : Prop :=
  Move P.inner a b ∧
  (∀ x y, P.inner x y → b x = b y → a x = a y) ∧
  (∀ x r, P.cross x r → b x = ρ r → a x = ρ r)

structure Reducible : Prop where
  connected : ∀ ρ, (∃ a, P.Phi ρ a) ∧
    (∀ a b, P.Phi ρ a → P.Phi ρ b → Path (P.ProperStep ρ) a b)
  bridge : ∀ ρ σ, Move P.ring ρ σ → ∃ a, P.Phi ρ a ∧ P.Phi σ a
  repair : ∀ ρ a, ∃ b, P.Phi ρ b ∧ Path (P.Down ρ) a b

/-- The one-root invariant checked by the reverse breadth-first search. -/
def Rooted (ρ : R → Color) : Prop :=
  ∃ root, P.Phi ρ root ∧ ∀ a, Path (P.Down ρ) a root

theorem down_preserves {ρ : R → Color} {a b : X → Color}
    (e : P.Down ρ a b) (h : P.Phi ρ a) : P.Phi ρ b :=
  ⟨fun x y edge eq => h.1 x y edge (e.2.1 x y edge eq),
   fun x r edge eq => h.2 x r edge (e.2.2 x r edge eq)⟩

theorem downPath_proper {ρ : R → Color} {a b : X → Color}
    (p : Path (P.Down ρ) a b) (h : P.Phi ρ a) : Path (P.ProperStep ρ) a b := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    have h' := P.down_preserves e h
    exact .cons ⟨h, e.1, h'⟩ (ih h')

theorem properStep_symm {ρ : R → Color} {a b : X → Color}
    (e : P.ProperStep ρ a b) : P.ProperStep ρ b a :=
  ⟨e.2.2, e.2.1.symm, e.1⟩

theorem reducible_of_rooted (h : ∀ ρ, P.Rooted ρ)
    (bridge : ∀ ρ σ, Move P.ring ρ σ → ∃ a, P.Phi ρ a ∧ P.Phi σ a) : P.Reducible := by
  constructor
  · intro ρ
    obtain ⟨root, good, reach⟩ := h ρ
    exact ⟨⟨root, good⟩, fun a b ha hb =>
      (P.downPath_proper (reach a) ha).trans
        ((P.downPath_proper (reach b) hb).reverse P.properStep_symm)⟩
  · exact bridge
  · intro ρ a
    obtain ⟨root, good, reach⟩ := h ρ
    exact ⟨root, good, reach a⟩

/-- Vertices whose current color is involved in no monochromatic edge. -/
def Clean (ρ : R → Color) (a : X → Color) (x : X) : Prop :=
  (∀ y, P.inner x y → a x ≠ a y) ∧
  (∀ y, P.inner y x → a y ≠ a x) ∧
  (∀ r, P.cross x r → a x ≠ ρ r)

/-- Algorithm 1 explores a change/swap only when every changed vertex is clean
in the current (reverse-search) coloring. -/
def ReverseStep (ρ : R → Color) (a b : X → Color) : Prop :=
  Move P.inner a b ∧ ∀ x, a x ≠ b x → P.Clean ρ a x

theorem reverseStep_sound {ρ : R → Color} {a b : X → Color}
    (h : P.ReverseStep ρ a b) : P.Down ρ b a := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · intro x y edge mono
    by_cases hx : a x = b x
    · by_cases hy : a y = b y
      · exact hx.symm.trans (mono.trans hy)
      · exact False.elim ((h.2 y hy).2.1 x edge mono)
    · exact False.elim ((h.2 x hx).1 y edge mono)
  · intro x r edge mono
    by_cases hx : a x = b x
    · exact hx.symm.trans mono
    · exact False.elim ((h.2 x hx).2.2 r edge mono)

theorem rooted_of_reverseReach {ρ : R → Color} {root : X → Color}
    (hroot : P.Phi ρ root) (allVisited : ∀ a, Path (P.ReverseStep ρ) root a) :
    P.Rooted ρ :=
  ⟨root, hroot, fun a => (allVisited a).reverse P.reverseStep_sound⟩

end Patch
end Recolor
