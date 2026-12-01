import Promotion

namespace Promotion.Graph
variable {V W : Type} {A : Promotion.Graph V} {B : Promotion.Graph W}

def inducedOn (B : Promotion.Graph W) (region : W → Prop) : Promotion.Graph {w // region w} where
  adj := fun u v => B.adj u.1 v.1
  sym := B.sym
  irr := fun u => B.irr u.1

theorem Development.inRegion {f : V → W} {inner : V → Prop} {inside five region : W → Prop}
    {c : V} (D : A.Development B f inner inside five c)
    (closed : ∀ w, inside w → ∀ u, B.Close w u → region u) (v : V) : region (f v) := by
  obtain ⟨x, ix, vx, _⟩ := D.spoke v
  exact closed _ (D.inside ix) _ (D.mapClose (A.flip vx))

/-- All short cycles used in the promotion lie in the closed disk. The cyclic
orders and degrees of its inner vertices are still those of the ambient graph. -/
theorem Development.inducedIn {f : V → W} {inner : V → Prop} {inside five region : W → Prop}
    {c : V} (D : A.Development B f inner inside five c)
    (closed : ∀ w, inside w → ∀ u, B.Close w u → region u)
    (fill : (B.inducedOn region).Filled (fun w => inside w.val) (fun w => five w.val)) :
    (∀ {p q}, f p = f q → p = q) ∧ (∀ p q, B.adj (f p) (f q) ↔ A.adj p q) := by
  let g (v : V) : {w // region w} := ⟨f v, D.inRegion closed v⟩
  have dev : A.Development (B.inducedOn region) g inner (fun w => inside w.val)
      (fun w => five w.val) c := by
    refine ⟨D.hom, D.center_inner, D.inside, D.spoke, ?_, ?_, D.blank⟩
    · intro x u v ix ux xv uv
      exact D.link ix ux xv (uv.elim (fun h => .inl (congrArg Subtype.val h)) Or.inr)
    · intro w e
      obtain ⟨v, cv, hw⟩ := D.star e
      exact ⟨v, cv, Subtype.ext hw⟩
  have h := dev.induced fill
  exact ⟨fun eq => h.1 (Subtype.ext eq), h.2⟩

end Promotion.Graph
