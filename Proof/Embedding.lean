import Lifting
import Mathlib.Data.Fintype.EquivFin

namespace Recolor

def Mixing {V : Type} (A : V → V → Prop) : Prop :=
  ∀ a b : V → Color, Proper A a → Proper A b → Path (GoodMove A) a b

def SubgraphMixing {W : Type} (H : W → W → Prop) : Prop :=
  ∀ A : W → W → Prop, (∀ x y, A x y → H x y) →
    (∀ x y, A x y → A y x) → Mixing A

variable {V W : Type}

/-- Pushing edges along an injection leaves each additional host vertex isolated. -/
def padded (f : V → W) (A : V → V → Prop) (x y : W) : Prop :=
  ∃ i j, f i = x ∧ f j = y ∧ A i j

noncomputable def preimage? (f : V → W) (w : W) : Option V := by
  classical
  exact if h : ∃ v, f v = w then some h.choose else none

theorem preimage_self (f : V → W) (hi : Function.Injective f) (v : V) :
    preimage? f (f v) = some v := by
  classical
  have h : ∃ u, f u = f v := ⟨v,rfl⟩
  simp only [preimage?,dif_pos h,Option.some.injEq]
  exact hi h.choose_spec

theorem Within.pull {k} {a b : W → Color} (s : Within k a b) (f : V → W)
    (hi : Function.Injective f) : Within k (a ∘ f) (b ∘ f) := by
  obtain ⟨ls,len,fixed⟩ := s
  refine ⟨ls.filterMap (preimage? f), le_trans (List.length_filterMap_le _ _) len, ?_⟩
  intro v outside
  apply fixed
  exact fun h => outside (List.mem_filterMap.mpr ⟨f v,h,preimage_self f hi v⟩)

theorem path_pull {A : V → V → Prop} {B : W → W → Prop} {a b : W → Color}
    (p : Path (GoodMove B) a b) (f : V → W) (hi : Function.Injective f)
    (maps : ∀ x y, A x y → B (f x) (f y)) : Path (GoodMove A) (a ∘ f) (b ∘ f) := by
  apply p.bindSteps (fun c => c ∘ f)
  intro u v m
  exact restricted_of_within (fun i j e => m.1 _ _ (maps i j e))
    (fun i j e => m.2.2 _ _ (maps i j e)) (m.2.1.within.pull f hi)

/-- Recoloring on all spanning subgraphs of a host also covers every graph
that injects into that host with its edges preserved. -/
theorem mixing_of_embedding {A : V → V → Prop} {H : W → W → Prop}
    (allMix : SubgraphMixing H) (f : V → W) (hi : Function.Injective f)
    (maps : ∀ x y, A x y → H (f x) (f y)) (sym : ∀ x y, A x y → A y x) : Mixing A := by
  classical
  intro a b ha hb
  let ext (c : V → Color) (w : W) : Color := ((preimage? f w).map c).getD 0
  have restrict (c : V → Color) : ext c ∘ f = c := funext (fun v => by
    simp [Function.comp_def,ext,preimage_self f hi])
  have proper (c : V → Color) (hc : Proper A c) : Proper (padded f A) (ext c) := by
    rintro _ _ ⟨i,j,rfl,rfl,e⟩
    simpa only [ext,preimage_self f hi, Option.map_some,Option.getD_some] using hc i j e
  have m := allMix (padded f A) (by rintro _ _ ⟨i,j,rfl,rfl,e⟩; exact maps i j e)
    (by rintro _ _ ⟨i,j,rfl,rfl,e⟩; exact ⟨j,i,rfl,rfl,sym i j e⟩)
    (ext a) (ext b) (proper a ha) (proper b hb)
  have p := path_pull (A := A) m f hi (fun i j e => ⟨i,j,rfl,rfl,e⟩)
  rwa [restrict,restrict] at p

theorem mixing_vr {V : Type} {A : V → V → Prop} (m : Mixing A) {k : Nat} (hk : 2 ≤ k)
    {a b : V → Color} (ha : Proper A a) (hb : Proper A b) : Path (VR A k) a b :=
  (m a b ha hb).bindSteps id (fun s => .single (goodMove_vr s hk))

end Recolor
