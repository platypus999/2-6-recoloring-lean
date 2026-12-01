import ambient.Polygons
import unavoidability.ChartCuts

namespace Recolor.Separation
open Promotion Promotion.Graph
variable {V : Type} [Finite V] {B : Graph V} {t : V → V → V}

noncomputable def commonCard (adj : V → V → Prop) (u v : V) : Nat := Nat.card {w : V // adj u w ∧ adj v w}

theorem commonCard_pair {u v a b : V} (distinct : a ≠ b)
    (ha : B.adj u a ∧ B.adj v a) (hb : B.adj u b ∧ B.adj v b)
    (complete : ∀ w, B.adj u w → B.adj v w → w = a ∨ w = b) : commonCard B.adj u v = 2 := by
  change ({w | B.adj u w ∧ B.adj v w} : Set V).ncard = 2
  apply Set.ncard_eq_two.mpr
  refine ⟨a,b,distinct,?_⟩
  ext w
  change (B.adj u w ∧ B.adj v w) ↔ w ∈ ({a,b} : Set V)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => complete _ h.1 h.2, by rintro (rfl|rfl) <;> assumption⟩

private theorem rimEdgeOfNext {n : Nat} {u : V} (T : B.Tour t n u)
    (rules : TurnRules (B := B) t) (i : Nat) (hi : i < n) : B.adj (T.val i) (T.val ((i+1)%n)) :=
  T.next i hi ▸ (rules (T.edge i hi)).1

private theorem three_spokes {u : V} (T : B.Tour t 3 u) (rules : TurnRules (B := B) t) :
    ∃ v, B.adj u v ∧ commonCard B.adj u v = 2 := by
  refine ⟨T.val 0,T.edge 0 (by decide),commonCard_pair (a := T.val 1) (b := T.val 2) ?_ ?_ ?_ ?_⟩
  · exact fun (h : T.val 1 = T.val 2) => by have := T.injective 1 2 (by decide) (by decide) h; omega
  · exact ⟨T.edge 1 (by decide),rimEdgeOfNext T rules 0 (by decide)⟩
  · exact ⟨T.edge 2 (by decide),B.sym (rimEdgeOfNext T rules 2 (by decide))⟩
  · intro w hw hv
    obtain ⟨i,hi,rfl⟩ := T.complete w hw
    interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (B.irr _ hv)

private theorem four_spokes {u : V} (T : B.Tour t 4 u) (F : Family B)
    (mk : BuildsShort F t) (rules : TurnRules (B := B) t) :
    ∃ v, B.adj u v ∧ commonCard B.adj u v = 2 := by
  have radial (i : Fin 4) : B.adj u (T.val i) := T.edge i i.isLt
  have rim (i : Fin 4) := rimEdgeOfNext T rules i i.isLt
  have ne (i j : Fin 4) (h : i ≠ j) : T.val i ≠ T.val j :=
    fun e => h (Fin.ext (T.injective i j i.isLt j.isLt e))
  by_cases chord : B.adj (T.val 0) (T.val 2)
  · have nf : ¬(t u (T.val 0) = T.val 2 ∨ t u (T.val 2) = T.val 0) := by
      rw [T.next 0 (by decide),T.next 2 (by decide)]
      exact not_or_intro (ne 1 2 (by decide)) (ne 3 0 (by decide))
    obtain ⟨C,_,ring⟩ := triangle_cut F t mk rules (radial 0) (radial 2) chord nf
    have rem (z : V) (h : z ∉ C.ring) (e : B.adj u z) : z = T.val 1 ∨ z = T.val 3 := by
      obtain ⟨j,hj,rfl⟩ := T.complete z e
      rw [ring] at h
      interval_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | simp at h
    have hu : u ∈ C.ring := by simp [ring]
    obtain ⟨x,hx,ex⟩ := C.touchesInner u hu
    obtain ⟨y,hy,ey⟩ := C.touchesOuter u hu
    have xy : x ≠ y := fun h => Set.disjoint_left.mp C.disjoint (h ▸ hx) hy
    have exc : ¬B.adj (T.val 1) (T.val 3) := by
      intro e
      rcases rem x ((C.parts x).mp (.inl hx)) ex with ex | ex <;>
        rcases rem y ((C.parts y).mp (.inr hy)) ey with ey | ey <;> subst x <;> subst y
      · exact xy rfl
      · exact C.separated hx hy e
      · exact C.separated hx hy (B.sym e)
      · exact xy rfl
    refine ⟨T.val 1,radial 1,commonCard_pair (ne 0 2 (by decide))
      ⟨radial 0,B.sym (rim 0)⟩ ⟨radial 2,rim 1⟩ ?_⟩
    intro w hw hv
    obtain ⟨i,hi,rfl⟩ := T.complete w hw
    interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (B.irr _ hv) | exact False.elim (exc hv)
  · refine ⟨T.val 0,radial 0,commonCard_pair (ne 1 3 (by decide))
      ⟨radial 1,rim 0⟩ ⟨radial 3,B.sym (rim 3)⟩ ?_⟩
    intro w hw hv
    obtain ⟨i,hi,rfl⟩ := T.complete w hw
    interval_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (B.irr _ hv) | exact False.elim (chord hv)

private theorem two_spokes {u : V} (T : B.Tour t 2 u) (rules : TurnRules (B := B) t)
    (tours : ∀ {a b}, B.adj a b → ∃ n, ∃ U : B.Tour t n a, U.val 0 = b)
    (conn : ∀ w, Relation.ReflTransGen B.adj u w) : Nat.card V ≤ 3 := by
  let a := T.val 0
  let b := T.val 1
  have ua : B.adj u a := T.edge 0 (by decide)
  have ub : B.adj u b := T.edge 1 (by decide)
  have tua : t u a = b := T.next 0 (by decide)
  have tub : t u b = a := T.next 1 (by decide)
  have enclosed {v x y : V} (vx : B.adj v x) (hxy : t v x = y) (hyx : t v y = x) :
      ∀ z, B.adj v z → z = x ∨ z = y := by
    obtain ⟨n,U,start⟩ := tours vx
    have pos := U.pos
    have bound : n ≤ 2 := by
      by_contra! more
      have one := U.next 0 (by omega)
      have two := U.next 1 (by omega)
      rw [start,hxy,show (0+1)%n=1 from Nat.mod_eq_of_lt (by omega)] at one
      rw [←one,hyx,show (1+1)%n=2 from Nat.mod_eq_of_lt (by omega)] at two
      have := U.injective 0 2 (by omega) (by omega) (start.trans two)
      omega
    intro z vz
    obtain ⟨i,hi,rfl⟩ := U.complete z vz
    have small : i < 2 := by omega
    interval_cases i
    · exact .inl start
    · right
      have hn : n=2 := by omega
      have h := U.next 0 (by omega)
      simpa [start,hxy,hn] using h.symm
  have eu := enclosed ua tua tub
  have ea := enclosed (B.sym ua) (show t a u = b by rw [←tub]; exact (rules ub).2.2) (show t a b = u by rw [←tua]; exact (rules ua).2.1)
  have eb := enclosed (B.sym ub) (show t b u = a by rw [←tua]; exact (rules ua).2.2) (show t b a = u by rw [←tub]; exact (rules ub).2.1)
  have cover (z : V) : z ∈ ({u,a,b} : Set V) := by
    induction conn z with
    | refl => simp
    | @tail x y _ xy ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
      rcases ih with rfl | rfl | rfl
      · exact .inr (eu _ xy)
      · rcases ea _ xy with h | h <;> simp [h]
      · rcases eb _ xy with h | h <;> simp [h]
  have eq : (Set.univ : Set V) = {u,a,b} := Set.Subset.antisymm (fun x _ => cover x) (Set.subset_univ _)
  rw [← Set.ncard_univ,eq]
  have upper := Set.ncard_insert_le u ({a,b} : Set V)
  have upper' := Set.ncard_insert_le a ({b} : Set V)
  simp only [Set.ncard_singleton] at upper'
  omega

open FourColor
variable {D : Type} [Finite D] (G : Hypermap D)

theorem arity_three_of_card (hG : G.PlanarPlainCubicConnected) (nl : G.Bridgeless)
    (simple : SimpleEdges G) (large : 3 < Nat.card (Vertex G)) (d : D) : 3 ≤ G.arity d := by
  let hp := hG.base.base.plain
  let hc := hG.base.base.cubic
  let B := graph G hp nl
  have rules : TurnRules (B := B) (turn G) := fun e => triangleRules G simple hp hc e
  let T := dartTour G simple hp hc nl d
  have pos := T.pos
  match h : G.arity d with
  | 0 => omega
  | 1 =>
    let U : B.Tour (turn G) 1 (vertex G d) := h ▸ T
    exact False.elim (B.irr _ (rimEdgeOfNext U rules 0 (by decide)))
  | 2 =>
    let U : B.Tour (turn G) 2 (vertex G d) := h ▸ T
    have small := two_spokes U rules (fun e => ⟨_,vertexTour G simple hp hc nl e,
      vertexTour_start G simple hp hc nl e⟩) (primal_connected G hG.base.connected _)
    omega
  | _+3 => omega

theorem neighbor_three_of_card (hG : G.PlanarPlainCubicConnected) (nl : G.Bridgeless)
    (simple : SimpleEdges G) (large : 3 < Nat.card (Vertex G)) (v : Vertex G) :
    3 ≤ Nat.card {w : Vertex G // Adjacent G v w} := by
  induction v using Quotient.inductionOn with
  | _ d =>
    let B := graph G hG.base.base.plain nl
    change 3 ≤ (neighbors B (vertex G d)).ncard
    rw [card_tour B (dartTour G simple hG.base.base.plain hG.base.base.cubic nl d)]
    exact arity_three_of_card G hG nl simple large d

/-- A low-degree vertex in a connected simple spherical triangulation either
    exhausts a three-vertex sphere, or has a contractible incident edge. -/
theorem low_safe (hG : G.PlanarPlainCubicConnected) (nl : G.Bridgeless) (simple : SimpleEdges G)
    (d : D) (low : G.arity d ≤ 4) : Nat.card (Vertex G) ≤ 3 ∨
    ∃ v, Adjacent G (vertex G d) v ∧ commonCard (Adjacent G) (vertex G d) v = 2 := by
  let hp := hG.base.base.plain
  let hc := hG.base.base.cubic
  let B := graph G hp nl
  let F : Family B := ⟨RealizedCut G,realized_reverse G hG⟩
  have mk : BuildsShort F (turn G) := by
    intro vs hr hn e ch nf
    obtain ⟨C,eq,cert⟩ := cut_of_short_realized G hG simple vs hr hn e ch nf
    exact ⟨C,cert,eq⟩
  have rules : TurnRules (B := B) (turn G) := fun e => triangleRules G simple hp hc e
  let T := dartTour G simple hp hc nl d
  have pos := T.pos
  match h : G.arity d with
  | 0 => omega
  | 1 =>
    let U : B.Tour (turn G) 1 (vertex G d) := h ▸ T
    exact False.elim (B.irr _ (rimEdgeOfNext U rules 0 (by decide)))
  | 2 =>
    let U : B.Tour (turn G) 2 (vertex G d) := h ▸ T
    apply Or.inl (two_spokes U rules ?_ (primal_connected G hG.base.connected _))
    exact fun e => ⟨_,vertexTour G simple hp hc nl e, vertexTour_start G simple hp hc nl e⟩
  | 3 => exact Or.inr (three_spokes (h ▸ T) rules)
  | 4 => exact Or.inr (four_spokes (h ▸ T) F mk rules)
  | _+5 => omega

end Recolor.Separation
