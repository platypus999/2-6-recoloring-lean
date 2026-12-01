import ambient.Small
import ambient.PatchPlacement
import unavoidability.PatchEdges

namespace Recolor.Separation
open FourColor

/-- Contracting an admissible edge makes a strictly smaller triangulated
host. The original graph can keep every edge whose endpoints survive. -/
def Contracts : Prop := ∀ (H : Host), 6 < Nat.card H.V → ∀ u v : H.V, H.adj u v →
  commonCard H.adj u v = 2 → ∃ S : Host, Nat.card S.V < Nat.card H.V ∧
    ∃ f : {w : H.V // w ≠ u} → S.V, Function.Injective f ∧
      ∀ a b, H.adj a.val b.val → S.adj (f a) (f b)

theorem reduce_on (contract : Contracts) (H : Host) (large : 6 < Nat.card H.V)
    (ih : ∀ S : Host, Nat.card S.V < Nat.card H.V → SubgraphMixing S.adj)
    {X R : Type} (L : Placement H.V X R) (P : Patch X R) (fits : L.Fits P H.adj)
    (red : P.Reducible) (x : X) (v : H.V) (edge : H.adj (L.inside x) v)
    (count : commonCard H.adj (L.inside x) v = 2) : SubgraphMixing H.adj := by
  obtain ⟨S,smaller,f,inject,maps⟩ := contract H large _ v edge count
  intro A sub sym
  apply L.lift (fits.mono sub) red sym
  let g (e : Exterior R L.Other) : {w : H.V // w ≠ L.inside x} :=
    ⟨L.ext e, Ne.symm (L.different x e)⟩
  apply mixing_of_embedding (ih S smaller) (f ∘ g)
  · exact inject.comp (fun _ _ eq => L.ext_inj (congrArg Subtype.val eq))
  · exact fun e t a => maps (g e) (g t) (sub _ _ a)
  · exact fun e t a => sym _ _ a

theorem host_reduction (reduce : ∀ q ∈ Discharging.catalog, (Catalog.build q).patch.Reducible)
    (H : Host) (large : 6 < Nat.card H.V) :
    ∃ (X R : Type) (L : Placement H.V X R) (P : Patch X R),
      L.Fits P H.adj ∧ P.Reducible ∧ ∃ (x : X) (v : H.V),
        H.adj (L.inside x) v ∧ commonCard H.adj (L.inside x) v = 2 := by
  classical
  by_cases has : ∃ d : H.D, H.G.arity d ≤ 4
  · obtain ⟨d,low⟩ := has
    obtain ⟨P,red,fits⟩ := low_placement H d low
    rcases low_safe H.G H.spherical H.loopless H.simple d low with tiny | ⟨v,edge,count⟩
    · exact False.elim (Nat.not_le_of_lt large (le_trans tiny (by decide : 3 ≤ 6)))
    · exact ⟨_,_,_,P,fits,red,(),v,edge,count⟩
  · have md (d : H.D) : 5 ≤ H.G.arity d := by
      have h : ¬ H.G.arity d ≤ 4 := fun l => has ⟨d,l⟩
      omega
    obtain ⟨q,mem,appears⟩ := lemma22 H.G H.spherical H.loopless H.simple md
    obtain ⟨L,fit,f,inj,ind,_,toInner,stars⟩ := appears.placement mem
    let B := graph H.G H.spherical.base.base.plain H.loopless
    obtain ⟨u,v,mu,_,uv,num⟩ := patch_safe_edge B q mem f inj ind stars
    obtain ⟨i,ui⟩ := toInner u mu
    exact ⟨_,_,L,_,fit,reduce q mem,i,f v,ui ▸ uv,ui ▸ num⟩

theorem host_induction (contract : Contracts) (reduce : ∀ q ∈ Discharging.catalog,
    (Catalog.build q).patch.Reducible) (H : Host) : SubgraphMixing H.adj := by
  classical
  suffices aux : ∀ (n : Nat) (H : Host), Nat.card H.V = n → SubgraphMixing H.adj from
    aux _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H size
    have smallers (S : Host) (lt : Nat.card S.V < Nat.card H.V) := ih _ (lt.trans_eq size) S rfl
    by_cases small : Nat.card H.V ≤ 6
    · exact fun A sub _ => small_mixing A (fun x e => adjacent_irr H.G H.loopless x (sub _ _ e)) small
    have large : 6 < Nat.card H.V := Nat.lt_of_not_ge small
    obtain ⟨_,_,L,P,fit,red,x,v,edge,count⟩ := host_reduction reduce H large
    exact reduce_on contract H large smallers L P fit red x v edge count

/-- A finite graph represented as a subgraph of a finite simple triangulation
of the sphere. This representation permits extra vertices in the triangulation. -/
def HasTriangulatedEmbedding {V : Type} (A : V → V → Prop) : Prop :=
  ∃ H : Host, ∃ f : V → H.V, Function.Injective f ∧ ∀ x y, A x y → H.adj (f x) (f y)

theorem mixing_of_triangulation (hosts : ∀ H : Host, SubgraphMixing H.adj)
    {V : Type} {A : V → V → Prop} (h : HasTriangulatedEmbedding A)
    (sym : ∀ x y, A x y → A y x) : Mixing A := by
  obtain ⟨H,f,inj,maps⟩ := h
  exact mixing_of_embedding (hosts H) f inj maps sym

end Recolor.Separation
