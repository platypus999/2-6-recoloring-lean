import reducibility.Semantics

/-! A direct list-recoloring proof for patches of maximum inner degree five.
The ring remains fixed. Inner vertices that already agree with the requested
target can be protected throughout each stage. -/
namespace Recolor.Patch

variable {X R : Type} (P : Patch X R)

def Near (x y : X) : Prop := P.inner x y ∨ P.inner y x

theorem near_symm {x y : X} (h : P.Near x y) : P.Near y x := h.elim Or.inr Or.inl

def Neighbor (x : X) : X ⊕ R → Prop
  | .inl y => P.Near x y
  | .inr r => P.cross x r

def combine (a : X → Color) (ρ : R → Color) : X ⊕ R → Color := Sum.elim a ρ

def Accepts (ρ : R → Color) (a : X → Color) (x : X) (c : Color) : Prop :=
  ∀ u, P.Neighbor x u → combine a ρ u ≠ c

structure FiveBound where
  vertices : List X
  covers : ∀ x, x ∈ vertices
  neighbors : X → List (X ⊕ R)
  contains : ∀ x s, P.Neighbor x s → s ∈ neighbors x
  degree : ∀ x, (neighbors x).length ≤ 5
  loopless : ∀ x, ¬ P.inner x x

private theorem omitted {α : Type} [DecidableEq α] (p l : List α)
    (unique : p.Nodup) (len : l.length < p.length) : ∃ c ∈ p, c ∉ l := by
  induction p generalizing l with
  | nil => simp at len
  | cons c p ih =>
    by_cases h : c ∈ l
    · obtain ⟨notMem, unique⟩ := List.nodup_cons.mp unique
      have en := List.length_erase_of_mem h
      have ll : 0 < l.length := List.length_pos_of_mem h
      obtain ⟨d, hd, hm⟩ := ih (l.erase c) unique (by simp at len; omega)
      have ne : d ≠ c := fun e => notMem (e ▸ hd)
      exact ⟨d, List.mem_cons_of_mem _ hd, fun hh => hm ((List.mem_erase_of_ne ne).mpr hh)⟩
    · exact ⟨c, List.mem_cons_self, h⟩

theorem missing (l : List Color) (len : l.length ≤ 5) : ∃ c : Color, c ∉ l := by
  let p : List Color := [0,1,2,3,4,5]
  obtain ⟨c, _, hc⟩ := omitted p l (by decide) (by change l.length < 6; omega)
  exact ⟨c, hc⟩

theorem FiveBound.available (H : P.FiveBound) (ρ : R → Color) (a : X → Color) (x : X) :
    ∃ c, P.Accepts ρ a x c := by
  obtain ⟨c, miss⟩ := missing ((H.neighbors x).map (combine a ρ)) (by simpa using H.degree x)
  exact ⟨c, fun u hu eq => miss (List.mem_map.mpr ⟨u, H.contains x u hu, eq⟩)⟩

/-- A vertex that cannot change singly sees distinct colors at all its neighbors. -/
theorem FiveBound.frozen_unique (H : P.FiveBound) {ρ : R → Color} {a : X → Color} {x : X}
    (frozen : ¬ ∃ c, c ≠ a x ∧ P.Accepts ρ a x c)
    {u v : X ⊕ R} (hu : P.Neighbor x u) (hv : P.Neighbor x v)
    (same : combine a ρ u = combine a ρ v) : u = v := by
  classical
  letI : BEq (X ⊕ R) := ⟨fun a b => decide (a = b)⟩
  letI : LawfulBEq (X ⊕ R) := { eq_of_beq := fun h => of_decide_eq_true h, rfl := decide_eq_true rfl }
  apply Classical.byContradiction
  intro ne
  let ns := H.neighbors x
  have lu : u ∈ ns := H.contains x u hu
  have lv : v ∈ ns.erase u := (List.mem_erase_of_ne (Ne.symm ne)).mpr (H.contains x v hv)
  have nl := H.degree x
  have erased := List.length_erase_of_mem lu
  obtain ⟨c, hc⟩ := missing (a x :: (ns.erase u).map (combine a ρ)) (by
    simp only [List.length_cons, List.length_map]
    change ns.length ≤ 5 at nl
    omega)
  apply frozen
  refine ⟨c, fun e => hc (e ▸ List.mem_cons_self), ?_⟩
  intro z hz he
  apply hc
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  by_cases ze : z = u
  · exact ⟨v, lv, same.symm.trans (ze ▸ he)⟩
  · exact ⟨z, (List.mem_erase_of_ne ze).mpr (H.contains x z hz), he⟩

def setAt [DecidableEq X] (a : X → Color) (x : X) (c : Color) (y : X) : Color :=
  if y = x then c else a y

@[simp] theorem setAt_self [DecidableEq X] (a : X → Color) (x : X) (c : Color) :
    setAt a x c x = c := by simp [setAt]

theorem setAt_other [DecidableEq X] {a : X → Color} {x y : X} {c : Color} (h : y ≠ x) :
    setAt a x c y = a y := by simp [setAt, h]

theorem good_accepts {ρ : R → Color} {a : X → Color} (good : P.Phi ρ a) (x : X) :
    P.Accepts ρ a x (a x) := by
  intro z hz
  cases z with
  | inl y => exact hz.elim (fun e => Ne.symm (good.1 x y e)) (good.1 y x)
  | inr r => exact Ne.symm (good.2 x r hz)

theorem set_good [DecidableEq X] {ρ : R → Color} {a : X → Color} {x : X} {c : Color}
    (good : P.Phi ρ a) (acc : P.Accepts ρ a x c) :
    P.Phi ρ (setAt a x c) := by
  constructor
  · intro u v e
    by_cases hu : u = x
    · subst u
      have hv : v ≠ x := fun h => good.1 x v e (congrArg a h.symm)
      simpa [setAt, hv, combine] using Ne.symm (acc (.inl v) (Or.inl e))
    · by_cases hv : v = x
      · subst v
        simpa [setAt, hu, combine] using acc (.inl u) (Or.inr e)
      · simpa [setAt, hu, hv] using good.1 u v e
  · intro u r e
    by_cases hu : u = x
    · subst u; simpa [setAt, combine] using Ne.symm (acc (.inr r) e)
    · simpa [setAt, hu] using good.2 u r e

theorem single_recolor [DecidableEq X] {ρ : R → Color} {a : X → Color} {x : X} {c : Color}
    (good : P.Phi ρ a) (acc : P.Accepts ρ a x c) :
    Path (P.ProperStep ρ) a (setAt a x c) := by
  by_cases eq : a x = c
  · have same : setAt a x c = a := by funext v; by_cases h : v = x <;> simp [setAt,h,eq]
    rw [same]; exact .nil _
  · exact .single ⟨good, .one x (by simpa using eq) (fun _ h => setAt_other h),
      P.set_good good acc⟩

/-- If a frozen vertex sees its neighbor's color, only that neighbor supplies it. -/
private theorem accepts_after {ρ : R → Color} {a b : X → Color} {x y : X}
    (H : P.FiveBound) (frozen : ¬ ∃ c, c ≠ a x ∧ P.Accepts ρ a x c) (near : P.Near x y)
    (away : ∀ z, z ≠ x → z ≠ y → b z = a z) (moved : b y ≠ a y) :
    P.Accepts ρ b x (a y) := by
  intro u hu eq
  cases u with
  | inl z =>
    by_cases zy : z = y
    · subst z; exact moved eq
    · have zx : z ≠ x := by
        intro e; subst z
        exact hu.elim (H.loopless x) (H.loopless x)
      have hcol : a z = a y := (away z zx zy).symm.trans eq
      have h := H.frozen_unique P frozen hu (u := .inl z) (v := .inl y) near hcol
      exact zy (Sum.inl.inj h)
  | inr r =>
    have h := H.frozen_unique P frozen hu (u := .inr r) (v := .inl y) near eq
    cases h

private theorem good_of_changed {ρ : R → Color} {a b : X → Color} (good : P.Phi ρ a)
    (clean : ∀ x, a x ≠ b x → P.Accepts ρ b x (b x)) : P.Phi ρ b := by
  constructor
  · intro x y e eq
    by_cases hx : a x = b x
    · by_cases hy : a y = b y
      · exact good.1 x y e (hx.trans (eq.trans hy.symm))
      · exact clean y hy (.inl x) (Or.inr e) eq
    · exact clean x hx (.inl y) (Or.inl e) eq.symm
  · intro x r e eq
    by_cases hx : a x = b x
    · exact good.2 x r e (hx.trans eq)
    · exact clean x hx (.inr r) e eq.symm

/-- Move a specified neighbor away from its current color by touching only the
two endpoints. The path can use a swap when neither endpoint can change singly. -/
private theorem unblock [DecidableEq X] {ρ : R → Color} {a : X → Color} {x y : X}
    (H : P.FiveBound) (good : P.Phi ρ a) (edge : P.Near x y) :
    ∃ b, P.Phi ρ b ∧ Path (P.ProperStep ρ) a b ∧ b y ≠ a y ∧
      ∀ z, z ≠ x → z ≠ y → b z = a z := by
  classical
  have xy : x ≠ y := by intro he; subst y; exact edge.elim (H.loopless x) (H.loopless x)
  have diff : a x ≠ a y := (P.good_accepts good y) (.inl x) (P.near_symm edge)
  by_cases yf : ∃ c, c ≠ a y ∧ P.Accepts ρ a y c
  · obtain ⟨c, ch, hc⟩ := yf
    exact ⟨setAt a y c, P.set_good good hc, P.single_recolor good hc, by simpa,
      fun _ _ zy => setAt_other zy⟩
  by_cases xf : ∃ c, c ≠ a x ∧ P.Accepts ρ a x c
  · obtain ⟨c, ch, hc⟩ := xf
    let b := setAt a x c
    have gb := P.set_good good hc
    have hy : P.Accepts ρ b y (a x) := P.accepts_after H yf (P.near_symm edge)
      (fun z _ zx => setAt_other zx) (by simpa [b] using ch)
    exact ⟨setAt b y (a x), P.set_good gb hy,
      (P.single_recolor good hc).trans (P.single_recolor gb hy), by simpa using diff,
      fun z zx zy => (setAt_other zy).trans (setAt_other zx)⟩
  let b := setAt (setAt a x (a y)) y (a x)
  have bx : b x = a y := by simp [b, setAt, xy]
  have byy : b y = a x := by simp [b]
  have away : ∀ z, z ≠ x → z ≠ y → b z = a z :=
    fun z zx zy => (setAt_other zy).trans (setAt_other zx)
  have gx : P.Accepts ρ b x (b x) := bx ▸ P.accepts_after H xf edge away (by rw [byy]; exact diff)
  have gy : P.Accepts ρ b y (b y) := by
    rw [byy]
    exact P.accepts_after H yf (P.near_symm edge) (fun z zy zx => away z zx zy)
      (by rw [bx]; exact Ne.symm diff)
  have gb : P.Phi ρ b := P.good_of_changed good (by
    intro z ne
    by_cases zx : z = x
    · exact zx ▸ gx
    by_cases zy : z = y
    · exact zy ▸ gy
    exact False.elim (ne (away z zx zy).symm))
  have step : Move P.inner a b := by
    cases edge with
    | inl e => exact .swap x y e diff bx byy away
    | inr e => exact .swap y x e (Ne.symm diff) byy bx (fun z zy zx => away z zx zy)
  exact ⟨b, gb, .single ⟨good, step, gb⟩, by rw [byy]; exact diff, away⟩

private theorem force_one [DecidableEq X] (H : P.FiveBound) {ρ : R → Color} {a target : X → Color}
    (ha : P.Phi ρ a) (ht : P.Phi ρ target) (locked : X → Prop) (agree : ∀ y, locked y → a y = target y)
    (x : X) : ∃ b, P.Phi ρ b ∧ Path (P.ProperStep ρ) a b ∧ b x = target x ∧
        ∀ y, locked y → b y = target y := by
  suffices aux : ∀ todo : List X, ∀ a : X → Color, P.Phi ρ a → (∀ y, locked y → a y = target y) →
      (∀ y, P.Near x y → a y = target x → y ∈ todo) →
      ∃ b, P.Phi ρ b ∧ Path (P.ProperStep ρ) a b ∧ b x = target x ∧
        ∀ y, locked y → b y = target y by
    exact aux H.vertices a ha agree (fun y _ _ => H.covers y)
  intro todo
  induction todo with
  | nil =>
    intro a good agreed covered
    have ok : P.Accepts ρ a x (target x) := by
      intro u hu eq
      cases u with
      | inl y => exact List.not_mem_nil (covered y hu eq)
      | inr r => exact (P.good_accepts ht x) (.inr r) hu eq
    refine ⟨setAt a x (target x), P.set_good good ok, P.single_recolor good ok, by simp, ?_⟩
    intro y hy
    by_cases yx : y = x
    · subst y; simp
    · exact (setAt_other yx).trans (agreed y hy)
  | cons y ys ih =>
    intro a good agreed covered
    by_cases done : a x = target x
    · exact ⟨a, good, .nil _, done, agreed⟩
    by_cases block : P.Near x y ∧ a y = target x
    · obtain ⟨b, gb, path, moved, away⟩ := P.unblock H good block.1
      have agree' : ∀ z, locked z → b z = target z := by
        intro z hz
        have zx : z ≠ x := by intro he; subst z; exact done (agreed x hz)
        have zy : z ≠ y := by
          intro he; subst z
          exact (P.good_accepts ht x) (.inl y) block.1 ((agreed y hz).symm.trans block.2)
        exact (away z zx zy).trans (agreed z hz)
      have covered' : ∀ z, P.Near x z → b z = target x → z ∈ ys := by
        intro z adj eq
        have zx : z ≠ x := by intro h; subst z; exact adj.elim (H.loopless x) (H.loopless x)
        have zy : z ≠ y := by intro h; subst z; exact moved (eq.trans block.2.symm)
        exact (List.mem_cons.mp (covered z adj ((away z zx zy).symm.trans eq))).resolve_left zy
      obtain ⟨b', gb', path', rest⟩ := ih b gb agree' covered'
      exact ⟨b', gb', path.trans path', rest⟩
    · apply ih a good agreed
      intro z adj eq
      exact (List.mem_cons.mp (covered z adj eq)).resolve_left (fun h => block (h ▸ And.intro adj eq))

/-- Any two compatible proper colorings are connected by permitted moves. -/
theorem FiveBound.connect (H : P.FiveBound) {ρ : R → Color} {a b : X → Color}
    (ha : P.Phi ρ a) (hb : P.Phi ρ b) : Path (P.ProperStep ρ) a b := by
  classical
  have fixSubset : ∀ xs : List X, ∃ t, P.Phi ρ t ∧ Path (P.ProperStep ρ) a t ∧
      ∀ x ∈ xs, t x = b x := by
    intro xs
    induction xs with
    | nil => exact ⟨a, ha, .nil _, by simp⟩
    | cons x xs ih =>
      obtain ⟨t, ht, path, locked⟩ := ih
      obtain ⟨t', ht', p', ex, tail⟩ := P.force_one H ht hb (· ∈ xs) locked x
      refine ⟨t', ht', path.trans p', ?_⟩
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun h => h ▸ ex) (tail z)
  obtain ⟨t, _, path, all⟩ := fixSubset H.vertices
  have eq : t = b := funext (fun x => all x (H.covers x))
  exact eq ▸ path

private theorem accepts_set [DecidableEq X] (noLoop : ∀ x, ¬ P.inner x x)
    {ρ : R → Color} {a : X → Color} {x : X} {c : Color} (ok : P.Accepts ρ a x c) :
    P.Accepts ρ (setAt a x c) x c := by
  intro z hz
  cases z with
  | inr r => exact ok (.inr r) hz
  | inl y =>
    have yx : y ≠ x := by intro e; subst y; exact hz.elim (noLoop x) (noLoop x)
    simpa [combine, setAt, yx] using ok (.inl y) hz

private theorem clean_iff_accepts {ρ : R → Color} {a : X → Color} {x : X} :
    P.Clean ρ a x ↔ P.Accepts ρ a x (a x) := by
  constructor
  · intro clean z hz
    cases z with
    | inr r => exact Ne.symm (clean.2.2 r hz)
    | inl y => exact hz.elim (fun e => Ne.symm (clean.1 y e)) (clean.2.1 y)
  · intro acc
    exact ⟨fun y e => Ne.symm (acc (.inl y) (Or.inl e)),
           fun y e => acc (.inl y) (Or.inr e),
           fun r e => Ne.symm (acc (.inr r) e)⟩

private theorem down_clean {ρ : R → Color} {a b : X → Color} (step : P.Down ρ a b)
    {x : X} (h : P.Clean ρ a x) : P.Clean ρ b x :=
  ⟨fun y e he => h.1 y e (step.2.1 x y e he),
   fun y e he => h.2.1 y e (step.2.1 y x e he),
   fun r e he => h.2.2 r e (step.2.2 x r e he)⟩

/-- All starting assignments, including those conflicting with the ring, can be repaired. -/
theorem FiveBound.repair (H : P.FiveBound) (ρ : R → Color) (a : X → Color) :
    ∃ b, P.Phi ρ b ∧ Path (P.Down ρ) a b := by
  classical
  have fixSubset : ∀ xs : List X, ∃ b, Path (P.Down ρ) a b ∧ ∀ x ∈ xs, P.Clean ρ b x := by
    intro xs
    induction xs with
    | nil => exact ⟨a, .nil _, by simp⟩
    | cons x xs ih =>
      obtain ⟨b, path, fixed⟩ := ih
      obtain ⟨c, hc⟩ := H.available P ρ b x
      by_cases same : b x = c
      · refine ⟨b, path, ?_⟩
        intro y hy
        obtain he|he := List.mem_cons.mp hy
        · subst y
          exact (P.clean_iff_accepts).mpr (same ▸ hc)
        · exact fixed y he
      let b' := setAt b x c
      have clean : P.Clean ρ b' x := (P.clean_iff_accepts).mpr (by
        change P.Accepts ρ (setAt b x c) x (setAt b x c x)
        rw [setAt_self]; exact P.accepts_set H.loopless hc)
      have move : Move P.inner b b' := .one x (by simpa [b']) (fun _ h => setAt_other h)
      have step : P.Down ρ b b' := P.reverseStep_sound ⟨move.symm, by
        intro z h
        by_cases zx : z = x
        · exact zx ▸ clean
        · exact False.elim (h (setAt_other zx))⟩
      refine ⟨b', path.trans (.single step), ?_⟩
      intro z hz
      exact (List.mem_cons.mp hz).elim (fun eq => eq ▸ clean) (fun e => P.down_clean step (fixed z e))
  obtain ⟨b, path, all⟩ := fixSubset H.vertices
  exact ⟨b, ⟨fun x y e => (all x (H.covers x)).1 y e,
              fun x r e => (all x (H.covers x)).2.2 r e⟩, path⟩

theorem FiveBound.reducible (H : P.FiveBound)
    (bridge : ∀ ρ σ, Move P.ring ρ σ → ∃ a, P.Phi ρ a ∧ P.Phi σ a) : P.Reducible := by
  refine ⟨?_, bridge, H.repair P⟩
  intro ρ
  obtain ⟨b, good, _⟩ := H.repair P ρ (fun _ => 0)
  exact ⟨⟨b, good⟩, fun _ _ h₁ h₂ => H.connect P h₁ h₂⟩
end Recolor.Patch
