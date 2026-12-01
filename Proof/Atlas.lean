import Tours

namespace Promotion.Graph

variable {V W : Type} {A : Graph V} {B : Graph W}

/-- A numbered chart. Chart zero is the wheel. Chart i+1 is empty if the
ith vertex is a blank and otherwise follows the cycle around that vertex. -/
abbrev Chart (n : Nat) := Fin (n+1)

def size (n : Nat) (word : List Nat) (t : Chart n) : Nat :=
  if t.val = 0 then n else word[t.val-1]?.getD 0

def anchor {n : Nat} (t : Chart n) : Key :=
  if t.val = 0 then .hub else .spoke (t.val-1)

def slot {n : Nat} (word : List Nat) (t : Chart n) (j : Nat) : Key :=
  if t.val = 0 then .spoke j else slotKey n (t.val-1) (size n word t) j

structure Atlas (A : Graph V) where
  n : Nat
  word : List Nat
  center : V
  code : V → Key
  inner : V → Bool

namespace Atlas
variable (K : Atlas A)

abbrev length (t : Chart K.n) := size K.n K.word t
abbrev entry (t : Chart K.n) (j : Nat) := slot K.word t j

def consecutive (a b : V) : Prop :=
  ∃ t : Chart K.n, ∃ j : Fin (K.length t),
    K.code a = K.entry t j ∧ K.code b = K.entry t (succ (K.length t) j)

def radial (a b : V) : Prop :=
  ∃ t : Chart K.n, K.code a = anchor t ∧
    ∃ j : Fin (K.length t), K.code b = K.entry t j

/-- These are finite properties of the abstract drawing and its table of names.
No host vertices or maps occur in these predicates. -/
structure Valid : Prop where
  centerKey : K.code K.center = .hub
  centerInner : K.inner K.center = true
  injective : ∀ x y, K.code x = K.code y → x = y
  lower : ∀ i : Fin K.n, let m := K.word[i.val]?.getD 0; m ≠ 0 → 5 ≤ m
  innerChart : ∀ x, K.inner x = true →
    ∃ t : Chart K.n, 0 < K.length t ∧ K.code x = anchor t
  spoke : ∀ x, ∃ y, K.inner y = true ∧ A.Close x y ∧ A.Close y K.center
  wheel : ∀ j : Fin K.n, ∃ v, A.adj K.center v ∧ K.code v = .spoke j
  neighbor : ∀ x y (t : Chart K.n), K.inner x = true → K.code x = anchor t →
    A.adj x y → ∃ j : Fin (K.length t), K.code y = K.entry t j
  fullChart : ∀ (t : Chart K.n) (j : Fin (K.length t)), ∃ x y,
    K.code x = anchor t ∧ K.code y = K.entry t j ∧ A.adj x y
  slotEdge : ∀ x y, K.consecutive x y → A.adj x y
  coverEdge : ∀ x y, A.adj x y →
    K.radial x y ∨ K.radial y x ∨ K.consecutive x y ∨ K.consecutive y x
  blank : ∀ w x y, A.adj K.center w → K.inner w = false →
    K.inner x = true → K.inner y = true → x ≠ K.center → y ≠ K.center → x ≠ y →
    A.adj K.center x → A.adj K.center y → A.adj w x → A.adj w y →
    ∃ i : Fin K.n, K.code w = .spoke i ∧ K.word[i.val]?.getD 0 = 0 ∧
      K.word[prev K.n i]?.getD 0 ≠ 0 ∧ K.word[succ K.n i]?.getD 0 ≠ 0

variable {inside five : W → Prop} (R : B.Rotation inside) {c : W} (H : B.Tour R.turn K.n c)

/-- What the oriented degree match at the center says about this host. -/
structure Matched : Prop where
  centerInside : inside c
  degrees : ∀ i : Fin K.n, K.word[i.val]?.getD 0 ≠ 0 →
    R.degree (H.val i) = K.word[i.val]?.getD 0 ∧ inside (H.val i)
  isolated : ∀ i : Fin K.n, K.word[i.val]?.getD 0 = 0 →
    K.word[prev K.n i]?.getD 0 ≠ 0 → K.word[succ K.n i]?.getD 0 ≠ 0 →
    ¬ five (H.val i)

noncomputable abbrev image (x : V) := R.interpret H (K.code x)
noncomputable abbrev coord (t : Chart K.n) (j : Nat) := R.interpret H (K.entry t j)

private theorem tour (ok : K.Valid) (matchH : K.Matched R H (five := five))
    (t : Chart K.n) (ht : 0 < K.length t) :
    ∃ T : B.Tour R.turn (K.length t) (R.interpret H (anchor t)),
      ∀ j, j < K.length t → K.coord R H t j = T.val j := by
  by_cases h : t.val = 0
  · have eqt : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h
    subst t
    exact ⟨H, fun _ _ => rfl⟩
  · let i : Fin K.n := ⟨t.val-1, by have := t.isLt; omega⟩
    let m := K.word[i.val]?.getD 0
    have len : K.length t = m := by simp [length, size, h, i, m]
    have hm : m ≠ 0 := by omega
    have spec := (matchH.degrees i hm).1
    let T := R.orbit H i i.isLt
    have img : R.interpret H (anchor t) = H.val i := by simp [anchor, h, Rotation.interpret, i]
    have target : R.degree (H.val i) = K.length t := spec.trans len.symm
    generalize hlen : K.length t = k
    rw [img]
    have eqk : R.degree (H.val i) = k := target.trans hlen
    let T' : B.Tour R.turn k (H.val i) := eqk ▸ T
    refine ⟨T', ?_⟩
    intro j hj
    have unchanged : T'.val j = T.val j := by
      dsimp [T']; cases eqk; rfl
    rw [unchanged]
    have hs := R.slot_interpret H i m j i.isLt (ok.lower i hm) spec (by omega)
    simpa [coord, entry, slot, h, len, i, T] using hs

private theorem edgeRadial (ok : K.Valid) (matchH : K.Matched R H (five := five))
    {x y : V} (e : K.radial x y) : B.adj (K.image R H x) (K.image R H y) := by
  obtain ⟨t, hx, j, hy⟩ := e
  obtain ⟨T, coord⟩ := K.tour R H ok matchH t (Nat.zero_lt_of_lt j.isLt)
  simpa only [image, hx, hy, ← coord _ j.isLt] using T.edge j j.isLt

private theorem edgeConsecutive (ok : K.Valid) (matchH : K.Matched R H (five := five))
    {x y : V} (e : K.consecutive x y) : B.adj (K.image R H x) (K.image R H y) := by
  obtain ⟨t, j, hx, hy⟩ := e
  have hpos := Nat.zero_lt_of_lt j.isLt
  obtain ⟨T, coord⟩ := K.tour R H ok matchH t hpos
  have en := R.triEdge (T.edge j j.isLt)
  rw [T.next j j.isLt] at en
  have a := (congrArg (R.interpret H) hx).trans (coord j j.isLt)
  have b := (congrArg (R.interpret H) hy).trans (coord _ (succ_lt hpos j))
  unfold image
  rw [a, b]
  exact en

private theorem reflectAt (ok : K.Valid) (matchH : K.Matched R H (five := five))
    {x u v : V} (ix : K.inner x = true) (safe : inside (K.image R H x))
    (xu : A.adj x u) (xv : A.adj x v)
    (h : B.Close (K.image R H u) (K.image R H v)) : A.Close u v := by
  obtain ⟨t, ht, hx⟩ := ok.innerChart x ix
  obtain ⟨T, coord⟩ := K.tour R H ok matchH t ht
  obtain ⟨i, iu⟩ := ok.neighbor x u t ix hx xu
  obtain ⟨j, jv⟩ := ok.neighbor x v t ix hx xv
  have hu : K.image R H u = T.val i := (congrArg (R.interpret H) iu).trans (coord i i.isLt)
  have hv : K.image R H v = T.val j := (congrArg (R.interpret H) jv).trans (coord j j.isLt)
  rw [hu, hv] at h
  have cons {i j : Fin (K.length t)} {u v : V} (a : K.code u = K.entry t i)
      (b : K.code v = K.entry t j) (order : R.turn (R.interpret H (anchor t)) (T.val i) = T.val j) :
      A.adj u v := by
    have eqidx := T.injective _ _ (succ_lt ht i) j.isLt ((T.next i i.isLt).symm.trans order)
    exact ok.slotEdge u v ⟨t, i, a, eqidx ▸ b⟩
  rcases h with eq | adj
  · have ij := T.injective i j i.isLt j.isLt eq
    exact .inl (ok.injective u v (iu.trans ((congrArg (K.entry t) ij).trans jv.symm)))
  · rw [image, hx] at safe
    rcases R.facial safe (T.edge i i.isLt) (T.edge j j.isLt) adj with order | order
    · exact .inr (cons iu jv order)
    · exact .inr (A.sym (cons jv iu order))

theorem development (ok : K.Valid) (matchH : K.Matched R H (five := five)) :
    A.Development B (K.image R H) (fun x => K.inner x = true) inside five K.center := by
  have insideAt : ∀ {x}, K.inner x = true → inside (K.image R H x) := by
    intro x ix
    obtain ⟨t, ht, eq⟩ := ok.innerChart x ix
    by_cases h : t.val = 0
    · simpa only [image, eq, anchor, if_pos h, Rotation.interpret] using matchH.centerInside
    · let i : Fin K.n := ⟨t.val-1, by have := t.isLt; omega⟩
      have hm : K.word[i.val]?.getD 0 ≠ 0 := by
        simpa [length, size, h, i, Nat.pos_iff_ne_zero] using ht
      simpa only [image, eq, anchor, if_neg h, Rotation.interpret, i] using (matchH.degrees i hm).2
  have hom : ∀ {u v}, A.adj u v → B.adj (K.image R H u) (K.image R H v) := by
    intro u v e
    rcases ok.coverEdge u v e with e | e | e | e
    · exact K.edgeRadial R H ok matchH e
    · exact B.sym (K.edgeRadial R H ok matchH e)
    · exact K.edgeConsecutive R H ok matchH e
    · exact B.sym (K.edgeConsecutive R H ok matchH e)
  refine ⟨hom, ok.centerInner, insideAt, ok.spoke, ?_, ?_, ?_⟩
  · intro x u v ix ux xv huv
    rcases ux with rfl | ux
    · exact xv
    rcases xv with rfl | xv
    · exact .inr ux
    exact K.reflectAt R H ok matchH ix (insideAt ix) (A.sym ux) xv huv
  · intro w e
    have ew : B.adj c w := by simpa [image, ok.centerKey, Rotation.interpret] using e
    obtain ⟨i, hi, iw⟩ := H.complete w ew
    obtain ⟨v, ev, eq⟩ := ok.wheel ⟨i, hi⟩
    exact ⟨v, ev, by simpa [image, eq, Rotation.interpret] using iw⟩
  · intro w x y cw notInner ix iy xnc ync xny cx cy wx wy
    obtain ⟨i, eq, m, l, r⟩ := ok.blank w x y cw (by simpa using notInner)
      ix iy xnc ync xny cx cy wx wy
    simpa [image, eq, Rotation.interpret] using matchH.isolated i m l r

/-- Every neighbor of the image of an inner vertex is already in the image.
With injectivity this gives a bijection of neighbor sets and equality of degrees. -/
theorem fullStars (ok : K.Valid) (matchH : K.Matched R H (five := five)) {x}
    (ix : K.inner x = true) (w : W) :
    B.adj (K.image R H x) w ↔ ∃ y, A.adj x y ∧ K.image R H y = w := by
  constructor
  · intro h
    obtain ⟨t, ht, hkey⟩ := ok.innerChart x ix
    obtain ⟨T, coord⟩ := K.tour R H ok matchH t ht
    rw [image, hkey] at h
    obtain ⟨j, hj, val⟩ := T.complete w h
    obtain ⟨x', y, eq, hy, edge⟩ := ok.fullChart t ⟨j, hj⟩
    have xe := ok.injective x' x (eq.trans hkey.symm)
    subst x'
    exact ⟨y, edge, (congrArg (R.interpret H) hy).trans ((coord j hj).trans val)⟩
  · rintro ⟨y, e, rfl⟩
    exact (K.development R H ok matchH).hom e

/-- Every oriented chart triangle maps to a triangular face, witnessed by
the actual rotation in the host. -/
theorem face (ok : K.Valid) (matchH : K.Matched R H (five := five))
    {x y z : V} (t : Chart K.n) (j : Fin (K.length t))
    (hx : K.code x = anchor t) (hy : K.code y = K.entry t j)
    (hz : K.code z = K.entry t (succ (K.length t) j)) :
    B.adj (K.image R H x) (K.image R H y) ∧
    R.turn (K.image R H x) (K.image R H y) = K.image R H z := by
  have ht := Nat.zero_lt_of_lt j.isLt
  obtain ⟨T, coord⟩ := K.tour R H ok matchH t ht
  have a := (congrArg (R.interpret H) hy).trans (coord j j.isLt)
  have b := (congrArg (R.interpret H) hz).trans (coord _ (succ_lt ht j))
  unfold image
  rw [hx, a, b]
  exact ⟨T.edge j j.isLt, T.next j j.isLt⟩

end Atlas
end Promotion.Graph
