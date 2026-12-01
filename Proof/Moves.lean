import reducibility.Semantics

namespace Recolor

variable {V : Type} {A : V → V → Prop} {a b : V → Color}

def Proper (A : V → V → Prop) (c : V → Color) : Prop :=
  ∀ x y, A x y → c x ≠ c y

def GoodMove (A : V → V → Prop) (a b : V → Color) : Prop :=
  Proper A a ∧ Move A a b ∧ Proper A b

def Within (k : Nat) (a b : V → Color) : Prop :=
  ∃ support : List V, support.length ≤ k ∧ ∀ v, v ∉ support → b v = a v

def VR (A : V → V → Prop) (k : Nat) (a b : V → Color) : Prop :=
  Proper A a ∧ a ≠ b ∧ Within k a b ∧ Proper A b

theorem goodMove_symm (h : GoodMove A a b) : GoodMove A b a :=
  ⟨h.2.2, h.2.1.symm, h.1⟩

theorem Move.ne_fun (h : Move A a b) : a ≠ b := by
  intro eq
  subst b
  cases h with
  | one x diff _ => exact diff rfl
  | swap x y _ diff left _ _ => exact diff left

theorem Move.within (h : Move A a b) : Within 2 a b := by
  cases h with
  | one x _ same =>
    exact ⟨[x], by simp, fun v hv => same v (by simpa using hv)⟩
  | swap x y _ _ _ _ same =>
    refine ⟨[x,y], by simp, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact same v hv.1 hv.2

theorem goodMove_vr (h : GoodMove A a b) {k : Nat} (hk : 2 ≤ k) : VR A k a b := by
  obtain ⟨s, len, covers⟩ := h.2.1.within
  exact ⟨h.1, h.2.1.ne_fun, ⟨s, Nat.le_trans len hk, covers⟩, h.2.2⟩

/-- Correctness of recoloring one endpoint first when the other endpoint does
not obstruct its new color. Both orientations of the edge predicate are allowed. -/
private theorem proper_middle (ha : Proper A a) (hb : Proper A b) (x y : V)
    (support : ∀ v, v ≠ x → v ≠ y → b v = a v)
    (free : (A x y ∨ A y x) → b x ≠ a y) [DecidableEq V] :
    Proper A (fun z => if z = x then b z else a z) := by
  intro u v e bad
  by_cases hu : u = x <;> by_cases hv : v = x
  · subst u; subst v; exact ha x x e rfl
  · subst u
    simp only [if_pos rfl, if_neg hv] at bad
    by_cases he : v = y
    · subst v; exact free (.inl e) bad
    · exact hb x v e (bad.trans (support v hv he).symm)
  · subst v
    simp only [if_pos rfl, if_neg hu] at bad
    by_cases he : u = y
    · subst u; exact free (.inr e) bad.symm
    · exact hb u x e ((support u hu he).trans bad)
  · simp only [if_neg hu, if_neg hv] at bad
    exact ha u v e bad

private theorem two_singles (ha : Proper A a) (hb : Proper A b) (x y : V)
    (hxy : x ≠ y) (cx : a x ≠ b x) (cy : a y ≠ b y)
    (support : ∀ v, v ≠ x → v ≠ y → b v = a v)
    (free : (A x y ∨ A y x) → b x ≠ a y) :
    Path (GoodMove A) a b := by
  classical
  let c : V → Color := fun z => if z = x then b z else a z
  have hc : Proper A c := proper_middle ha hb x y support free
  have m₁ : Move A a c := .one x (by simpa [c] using cx)
    (fun v hv => by simp [c, hv])
  have m₂ : Move A c b := by
    apply Move.one y
    · simpa [c, Ne.symm hxy] using cy
    · intro v hv
      by_cases he : v = x
      · simp [c, he]
      · simpa [c, he] using support v he hv
  exact .cons ⟨ha, m₁, hc⟩ (.single ⟨hc, m₂, hb⟩)

/-- Every proper two-vertex recoloring factors into one or two restricted moves
(Observation 5). The support may contain repeated or unchanged vertices. -/
theorem restricted_of_two (ha : Proper A a) (hb : Proper A b) (x y : V)
    (support : ∀ v, v ≠ x → v ≠ y → b v = a v) : Path (GoodMove A) a b := by
  classical
  by_cases hx : a x = b x
  · by_cases hy : a y = b y
    · have same : a = b := by
        funext v
        by_cases i : v = x
        · simpa [i] using hx
        by_cases j : v = y
        · simpa [j] using hy
        exact (support v i j).symm
      subst b; exact .nil _
    · exact .single ⟨ha, .one y hy (fun v hv => by
        by_cases i : v = x
        · simpa [i] using hx.symm
        exact support v i hv), hb⟩
  by_cases hy : a y = b y
  · exact .single ⟨ha, .one x hx (fun v hv => by
      by_cases j : v = y
      · simpa [j] using hy.symm
      exact support v hv j), hb⟩
  by_cases eq : x = y
  · subst y; exact .single ⟨ha, .one x hx (fun v hv => support v hv hv), hb⟩
  by_cases e : A x y ∨ A y x
  · by_cases left : b x = a y
    · by_cases right : b y = a x
      · cases e with
        | inl e => exact .single ⟨ha, .swap x y e (ha x y e) left right support, hb⟩
        | inr e => exact .single ⟨ha, .swap y x e (ha y x e) right left
              (fun v i j => support v j i), hb⟩
      · exact two_singles ha hb y x (Ne.symm eq) hy hx (fun v i j => support v j i) (fun _ => right)
    · exact two_singles ha hb x y eq hx hy support (fun _ => left)
  · exact two_singles ha hb x y eq hx hy support (fun h => False.elim (e h))

theorem restricted_of_within (ha : Proper A a) (hb : Proper A b) (h : Within 2 a b) :
    Path (GoodMove A) a b := by
  obtain ⟨s, len, support⟩ := h
  cases s with
  | nil =>
    have eq : b = a := funext (fun v => support v (by simp))
    subst b; exact .nil _
  | cons x tail =>
    cases tail with
    | nil => exact restricted_of_two ha hb x x (fun v hv _ => support v (by simpa using hv))
    | cons y rest =>
      cases rest with
      | nil => exact restricted_of_two ha hb x y (fun v hx hy => support v (by simp [hx, hy]))
      | cons z rest => simp at len

theorem Path.bindSteps {α β : Type} {E : α → α → Prop} {F : β → β → Prop}
    (f : α → β) (step : ∀ {a b}, E a b → Path F (f a) (f b)) {a b}
    (p : Path E a b) : Path F (f a) (f b) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact (step e).trans ih

theorem normalize_two {A : V → V → Prop} {a b : V → Color} (p : Path (VR A 2) a b) :
    Path (GoodMove A) a b :=
  p.bindSteps id (fun h => restricted_of_within h.1 h.2.2.2 h.2.2.1)

end Recolor
