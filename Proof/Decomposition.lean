import Embedding

namespace Recolor
variable {V X R : Type}

/-- Separate a patch and its ring from the other vertices of an arbitrary host. -/
structure Placement (V X R : Type) where
  inside : X → V
  rim : R → V
  one : Function.Injective inside
  two : Function.Injective rim
  disjoint : ∀ x r, inside x ≠ rim r

namespace Placement
variable (L : Placement V X R)

abbrev Other := {v : V // (∀ x, L.inside x ≠ v) ∧ (∀ r, L.rim r ≠ v)}
def ext : Exterior R L.Other → V := Sum.elim L.rim Subtype.val
def vertexMap : Whole X R L.Other → V := Sum.elim L.inside L.ext

theorem ext_inj : Function.Injective L.ext := by
  rintro (r|o) (t|p) eq
  · exact congrArg Sum.inl (L.two eq)
  · exact False.elim (p.2.2 r eq)
  · exact False.elim (o.2.2 t eq.symm)
  · exact congrArg Sum.inr (Subtype.ext eq)

theorem different (x : X) (e : Exterior R L.Other) : L.inside x ≠ L.ext e := by
  cases e with
  | inl r => exact L.disjoint x r
  | inr o => exact o.2.1 x

noncomputable def equiv : Whole X R L.Other ≃ V := Equiv.ofBijective L.vertexMap (by
  classical
  constructor
  · rintro (x|e) (y|f) eq
    · exact congrArg Sum.inl (L.one eq)
    · exact False.elim (L.different x f eq)
    · exact False.elim (L.different y e eq.symm)
    · exact congrArg Sum.inr (L.ext_inj eq)
  · intro v
    by_cases h : ∃ x, L.inside x = v
    · exact ⟨.inl h.choose,h.choose_spec⟩
    by_cases p : ∃ r, L.rim r = v
    · exact ⟨.inr (.inl p.choose),p.choose_spec⟩
    exact ⟨.inr (.inr ⟨v,fun x e => h ⟨x,e⟩,fun r e => p ⟨r,e⟩⟩),rfl⟩)

def frame (A : V → V → Prop) : Frame X R L.Other where
  inner := fun x y => A (L.inside x) (L.inside y)
  cross := fun x r => A (L.inside x) (L.rim r)
  outer := fun e f => A (L.ext e) (L.ext f)

structure Fits (P : Patch X R) (A : V → V → Prop) : Prop where
  inner : ∀ x y, A (L.inside x) (L.inside y) → P.inner x y ∨ P.inner y x
  cross : ∀ x r, A (L.inside x) (L.rim r) → P.cross x r
  ring : ∀ r t, A (L.rim r) (L.rim t) → P.ring r t ∨ P.ring t r
  closed : ∀ x (o : L.Other), ¬ A (L.inside x) o.val

theorem Fits.mono {L : Placement V X R} {P : Patch X R} {A B : V → V → Prop}
    (h : L.Fits P B) (sub : ∀ x y, A x y → B x y) : L.Fits P A where
  inner := fun x y e => h.inner x y (sub _ _ e)
  cross := fun x r e => h.cross x r (sub _ _ e)
  ring := fun r t e => h.ring r t (sub _ _ e)
  closed := fun x o e => h.closed x o (sub _ _ e)

theorem frame_iff {A : V → V → Prop} {P : Patch X R} (h : L.Fits P A)
    (sym : ∀ x y, A x y → A y x) (i j : Whole X R L.Other) :
    (L.frame A).adj i j ↔ A (L.equiv i) (L.equiv j) := by
  cases i with
  | inl x =>
    cases j with
    | inl y => rfl
    | inr t => cases t with
      | inl r => rfl
      | inr o => exact ⟨False.elim, h.closed x o⟩
  | inr t =>
    cases j with
    | inr u => rfl
    | inl x => cases t with
      | inl r => exact ⟨sym _ _,sym _ _⟩
      | inr o => exact ⟨False.elim,fun e => h.closed x o (sym _ _ e)⟩

/-- Lemma 23 on the original vertex type, including proper endpoints that
may violate added triangulation edges. -/
theorem lift {A : V → V → Prop} {P : Patch X R} (fits : L.Fits P A) (red : P.Reducible)
    (sym : ∀ x y, A x y → A y x) (small : Mixing (L.frame A).outer) : Mixing A := by
  intro a b ha hb
  let F := L.frame A
  have h : F.InPatch P := ⟨fits.inner,fits.cross,fits.ring⟩
  have tag (c : V → Color) : join (c ∘ L.inside) (c ∘ L.ext) = c ∘ L.equiv := by
    funext v
    cases v <;> rfl
  have proper (c : V → Color) (hc : Proper A c) : Proper F.adj (join (c ∘ L.inside) (c ∘ L.ext)) := by
    rw [tag]
    exact fun i j e => hc _ _ ((L.frame_iff fits sym i j).mp e)
  have p := F.lemma23 P h red (small (a ∘ L.ext) (b ∘ L.ext)
    (fun _ _ e => ha _ _ e) (fun _ _ e => hb _ _ e)) (proper a ha) (proper b hb)
  rw [tag,tag] at p
  have q := path_pull (A := A) p L.equiv.symm L.equiv.symm.injective (fun x y e =>
    (L.frame_iff fits sym _ _).mpr (by simpa using e))
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using q

end Placement
end Recolor
