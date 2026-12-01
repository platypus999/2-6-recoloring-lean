import Triangulated
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Recolor
open Separation

abbrev Coloring {V : Type} (G : SimpleGraph V) := {c : V → Color // Proper G.Adj c}

/-- The paper's graph C_{k,6}(G). Its vertices are proper colorings; distinct
colorings are adjacent exactly when their differences are supported on at most k vertices. -/
def reconfiguration {V : Type} (G : SimpleGraph V) (k : Nat) : SimpleGraph (Coloring G) where
  Adj := fun a b => a ≠ b ∧ Within k a.val b.val
  symm := by
    constructor
    rintro a b ⟨ne,ls,len,h⟩
    exact ⟨ne.symm,ls,len,fun v hv => (h v hv).symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def differences {V : Type} [Fintype V] (a b : V → Color) : Finset V :=
  Finset.univ.filter (fun v => a v ≠ b v)

/-- The list-support definition agrees with the manuscript's cardinality of
the set of vertices at which the two colorings differ. -/
theorem reconfiguration_adj_iff {V : Type} [Fintype V] (G : SimpleGraph V) (k : Nat)
    (a b : Coloring G) :
    (reconfiguration G k).Adj a b ↔ a ≠ b ∧ (differences a.val b.val).card ≤ k := by
  classical
  change (a ≠ b ∧ _) ↔ _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ls,len,fix⟩
    have sub : differences a.val b.val ⊆ ls.toFinset := by
      intro v hv
      have neq := (Finset.mem_filter.mp hv).2
      exact List.mem_toFinset.mpr (by by_contra off; exact neq (fix v off).symm)
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans len)
  · intro hk
    refine ⟨(differences a.val b.val).toList,by simpa using hk,?_⟩
    intro v hv
    by_contra neq
    exact hv (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm neq⟩))

theorem reachable_of_vr {V : Type} (G : SimpleGraph V) (k : Nat) {a b : V → Color}
    (p : Path (VR G.Adj k) a b) (ha : Proper G.Adj a) (hb : Proper G.Adj b) :
    (reconfiguration G k).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a m b step _ ih =>
    have edge : (reconfiguration G k).Adj ⟨a,ha⟩ ⟨m,step.2.2.2⟩ :=
      ⟨fun eq => step.2.1 (congrArg Subtype.val eq),step.2.2.1⟩
    exact edge.reachable.trans (ih step.2.2.2 hb)

theorem host_colorable (H : Host) : ∃ c, Proper H.adj c := by
  classical
  suffices aux : ∀ (n : Nat) (H : Host), Nat.card H.V = n → ∃ c, Proper H.adj c from aux _ H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H size
    by_cases small : Nat.card H.V ≤ 6
    · letI := Fintype.ofFinite H.V
      obtain ⟨f⟩ : Nonempty (H.V ↪ Fin 6) := Function.Embedding.nonempty_of_card_le (by
        simpa only [←Nat.card_eq_fintype_card,Nat.card_fin] using small)
      exact ⟨f,fun x y e eq => adjacent_irr H.G H.loopless x (by simpa [f.injective eq] using e)⟩
    have large : 6 < Nat.card H.V := Nat.lt_of_not_ge small
    obtain ⟨X,R,L,P,fit,red,x,v,uv,count⟩ := host_reduction Catalog.lemma18 H large
    obtain ⟨S,lt,f,_inj,maps⟩ := contracts H large _ v uv count
    obtain ⟨c,hc⟩ := ih _ (lt.trans_eq size) S rfl
    let g (e : Exterior R L.Other) := f ⟨L.ext e, Ne.symm (L.different x e)⟩
    let F := L.frame H.adj
    have proper : Proper F.outer (c ∘ g) := fun i j e => hc _ _ (maps _ _ e)
    obtain ⟨a,good⟩ := (red.connected (boundary (c ∘ g))).1
    let col := join a (c ∘ g)
    have pc : Proper F.adj col := F.proper_of_phi P ⟨fit.inner,fit.cross,fit.ring⟩ proper good
    refine ⟨col ∘ L.equiv.symm,fun i j e => pc _ _ ?_⟩
    apply (L.frame_iff fit (fun _ _ => adjacent_symm H.G H.spherical.base.base.plain) _ _).mpr
    simpa using e

theorem coloring_of_embedding {V : Type} (G : SimpleGraph V)
    (h : HasTriangulatedEmbedding G.Adj) : Nonempty (Coloring G) := by
  obtain ⟨H,f,_,maps⟩ := h
  obtain ⟨c,hc⟩ := host_colorable H
  exact ⟨⟨c ∘ f,fun x y e => hc _ _ (maps x y e)⟩⟩

theorem connected_of_triangulated_embedding {V : Type} (G : SimpleGraph V)
    (h : HasTriangulatedEmbedding G.Adj) (k : Nat) (hk : 2 ≤ k) :
    (reconfiguration G k).Connected := by
  letI := coloring_of_embedding G h
  exact ⟨fun a b => reachable_of_vr G k (theorem3_of_triangulated_embedding G h k hk
    a.val b.val a.property b.property) a.property b.property⟩

#print axioms connected_of_triangulated_embedding
end Recolor
