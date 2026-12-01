import ambient.Polygons
import ambient.Orient
import unavoidability.ChartCuts
import atlas.Faces

open FourColor Equiv Equiv.Perm Promotion Promotion.Graph
namespace Recolor.Separation
open Discharging Discharging.Degree
variable {D : Type} [Finite D] (G : Hypermap D)

def family (hG : G.PlanarPlainCubicConnected) (nl : G.Bridgeless) :
    Family (graph G hG.base.base.plain nl) where
  accepts := RealizedCut G
  reverse := realized_reverse G hG

theorem builds (hG : G.PlanarPlainCubicConnected) (nl : G.Bridgeless) (simple : SimpleEdges G) :
    BuildsShort (family G hG nl) (turn G) := by
  intro vs hr hn edges chords nf
  obtain ⟨C, hr, witness⟩ := cut_of_short_realized G hG simple vs hr hn edges chords nf
  exact ⟨C, witness, hr⟩

theorem degree_card (simple : SimpleEdges G) (hp : G.Plain) (hc : G.Cubic) (nl : G.Bridgeless)
    (v : Vertex G) : (neighbors (graph G hp nl) v).ncard = degree G v :=
  Quotient.inductionOn v (fun d => card_tour (graph G hp nl) (dartTour G simple hp hc nl d))

theorem catalog_digits (s : Nat × List Nat) (hs : s ∈ catalog) (i : Fin s.1)
    (hn : entry s.2 i ≠ 0) : entry s.2 i = 5 ∨ entry s.2 i = 6 ∨ entry s.2 i = 7 := by
  have all : catalog.all (fun s => (List.finRange s.1).all (fun i =>
      let k := entry s.2 i; k == 0 || k == 5 || k == 6 || k == 7)) = true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp all s hs) i (Catalog.mem_finRange i)
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  tauto

theorem recover_degree {n m : Nat} (lo : 5 ≤ n) (small : m=5 ∨ m=6 ∨ m=7)
    (h : degreeClass n = degreeClass m) : n=m := by
  by_cases h5 : n ≤ 5
  · have hn : n = 5 := by omega
    subst n; rcases small with rfl | rfl | rfl <;> simp_all [degreeClass]
  by_cases h6 : n = 6
  · subst n; rcases small with rfl | rfl | rfl <;> simp_all [degreeClass]
  by_cases h7 : n = 7
  · subst n; rcases small with rfl | rfl | rfl <;> simp_all [degreeClass]
  have hn : ¬ n ≤ 5 := by omega
  rcases small with rfl | rfl | rfl <;> simp [degreeClass,hn,h6,h7] at h

def ActualFace (u v w : Vertex G) := Adjacent G u v ∧ (turn G u v = w ∨ turn G v u = w)

/-- A strong appearance in the simple primal triangulation of the given
hypermap. Edges, facial incidences, inner stars and the vertex injection
are all part of the conclusion. -/
structure AppearsStrongly (s : Nat × List Nat) : Prop where
  realization : ∃ f : (Catalog.build s).V → Vertex G,
    Function.Injective f ∧
    (∀ x y, Adjacent G (f x) (f y) ↔ (Catalog.build s).graph.adj x y) ∧
    (∀ x, (Catalog.atlas s).inner x = true → ∀ w, Adjacent G (f x) w ↔
      ∃ y, (Catalog.build s).graph.adj x y ∧ f y = w) ∧
    (∀ x y z, (x.val,y.val,z.val) ∈ Catalog.boundedFaces s → ActualFace G (f x) (f y) (f z))

noncomputable def assignment {hG : G.PlanarPlainCubicConnected} {nl : G.Bridgeless}
    (L : Choice (family G hG nl)) (x : D) : Degree := by
  classical
  exact if L.inside (vertex G x) then degreeClass (G.arity x) else eightPlus

theorem match_word {c : Nat} {ds : List Degree} (app : appears c ds = true) :
    ∃ w, (c,w) ∈ catalog ∧ ∃ s < c, ∃ rev, ∀ i < c,
      fitsEntry c w i (orientedDegree c ds s rev i) = true := by
  obtain ⟨⟨k,w⟩,mem,hit⟩ := List.any_eq_true.mp app
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true] at hit
  obtain ⟨rfl,s,hs,yes⟩ := hit
  have aligns : ∃ rev, aligned k w ds s rev = true := yes.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨rev,hh⟩ := aligns
  exact ⟨w,mem,s,hs,rev,fun i hi => List.all_eq_true.mp hh i (List.mem_range.mpr hi)⟩

theorem strong_at_match (hG : G.PlanarPlainCubicConnected) (nl : G.Bridgeless)
    (simple : SimpleEdges G) (lo : ∀ d, 5 ≤ G.arity d) (L : Choice (family G hG nl))
    (d : D) (interior : L.inside (vertex G d))
    (app : appears (G.arity d) (degreeRim G (assignment G L) d) = true) :
    ∃ s ∈ catalog, AppearsStrongly G s := by
  classical
  let B := graph G hG.base.base.plain nl
  have rules : TurnRules (B := B) (turn G) := fun e => triangleRules G simple hG.base.base.plain hG.base.base.cubic e
  have cycles := builds G hG nl simple
  have facial : TrianglesFacial G L.inside := choice_facial _ _ cycles rules L
  let R := rotation G simple hG.base.base.plain hG.base.base.cubic nl L.inside facial
  let T := dartTour G simple hG.base.base.plain hG.base.base.cubic nl d
  obtain ⟨word, mem, j, hj, rev, fits⟩ := match_word app
  let s := (G.arity d, word)
  let H := T.oriented R j hj rev
  let q (i : Nat) := j + (if rev then G.arity d - i else i)
  let atD (i : Nat) := G.edge ((G.face ^ q i) d)
  have hval (i : Nat) : H.val i = vertex G (atD i) := by
    rw [show H.val i = T.val ((q i)%G.arity d) from T.oriented_val R hj rev i]
    exact congrArg (fun x => vertex G (G.edge x)) (power_wrap G d _)
  have hd (i : Nat) : orientedDegree (G.arity d) (degreeRim G (assignment G L) d) j rev i =
      assignment G L (atD i) := by
    have hi : q i % G.arity d < G.arity d := Nat.mod_lt _ (G.arity_pos d)
    change (degreeRim G _ d)[q i % G.arity d]?.getD five = _
    rw [List.getElem?_eq_getElem (by rwa [degreeRim_length]), Option.getD_some]
    simp only [degreeRim, orbitList, List.getElem_map, List.getElem_range]
    rw [power_wrap G d]
  have card (v : Vertex G) := degree_card G simple hG.base.base.plain hG.base.base.cubic nl v
  have minD : ∀ v, 5 ≤ (neighbors B v).ncard := fun v =>
    card v ▸ Quotient.inductionOn v (fun x => lo x)
  have m : (Catalog.atlas s).Matched (R.oriented rev) H (five := L.five) := by
    constructor
    · exact interior
    · intro i nonzero
      change entry word i ≠ 0 at nonzero
      have small := catalog_digits s mem i nonzero
      change entry word i = 5 ∨ entry word i = 6 ∨ entry word i = 7 at small
      have fit := fits i i.isLt
      rw [hd] at fit
      have hcode : assignment G L (atD i) = degreeClass (entry word i) := by
        simpa [fitsEntry, nonzero] using fit
      have present : L.inside (vertex G (atD i)) := by
        by_contra hn
        simp [assignment, hn] at hcode
        rcases small with e | e | e <;> simp [e,degreeClass] at hcode
      have eq : G.arity (atD i) = entry word i := recover_degree (lo _) small
        (by simpa [assignment, present] using hcode)
      rw [hval, Rotation.oriented_degree]
      exact ⟨eq,present⟩
    · intro i blank l r hf
      have ff := fits i i.isLt
      rw [hd] at ff
      change entry word i = 0 at blank
      change entry word ((i.val+s.1-1)%s.1) ≠ 0 at l
      change entry word ((i.val+1)%s.1) ≠ 0 at r
      have no5 : assignment G L (atD i) ≠ five := by simpa [fitsEntry, blank, l, r, s] using ff
      rcases hf with ⟨inside,d5⟩
      rw [hval] at inside d5
      rw [card] at d5
      change G.arity (atD i) = 5 at d5
      exact no5 (by simp [assignment, inside, d5,degreeClass])
  have fill := choice_filled _ _ cycles rules minD L
  have strong := Catalog.strong_of_match s mem (R.oriented rev) H m L.closed fill
  refine ⟨s,mem,⟨(Catalog.atlas s).image (R.oriented rev) H, fun {_ _} e => strong.injective e,
      strong.induced,strong.full,?_⟩⟩
  intro x y z hs
  have hf := strong.faces x y z hs
  refine ⟨hf.1, ?_⟩
  cases rev with
  | false => exact .inl hf.2
  | true => exact .inr hf.2

end Recolor.Separation
