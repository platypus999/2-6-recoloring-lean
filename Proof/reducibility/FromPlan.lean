import reducibility.Tree
import certificates.AllBridges

namespace Recolor.Peel
open Recolor.Catalog

/-- Changing vertex names on a move. -/
private theorem moveRename {A X : Type} {E : A → A → Prop} {F : X → X → Prop}
    (f : A → X) (g : X → A) (gf : ∀ a, g (f a) = a) (fg : ∀ x, f (g x) = x)
    (edges : ∀ a b, E a b → F (f a) (f b)) {u v : A → Color} (h : Move E u v) :
    Move F (u ∘ g) (v ∘ g) := by
  cases h with
  | one a ch same =>
    refine .one (f a) (by simpa [Function.comp_def,gf] using ch) ?_
    intro x hx
    exact same (g x) (fun eq => hx ((fg x).symm.trans (congrArg f eq)))
  | swap a b ed ch l r same =>
    refine .swap (f a) (f b) (edges a b ed) (by simpa [Function.comp_def,gf] using ch)
      (by simpa [Function.comp_def,gf] using l) (by simpa [Function.comp_def,gf] using r) ?_
    intro x ha hb
    exact same (g x) (fun eq => ha ((fg x).symm.trans (congrArg f eq)))
      (fun eq => hb ((fg x).symm.trans (congrArg f eq)))

def drawingData (s : Drawing) : Input s.R := ⟨s.xx,s.ringNeighbors⟩

def coversLabels (s : Drawing) (p : Plan) : Bool :=
  p.vertices.all (fun x => p.label x < s.inner.length) &&
    (List.range s.inner.length).all (fun i => p.vertices.any fun x => p.label x == i) &&
    p.vertices.all (fun x => p.vertices.all (fun y => p.label x != p.label y || decide (x = y)))

theorem transport_root (s : Drawing) (p : Plan) (coversAll : coversLabels s p = true)
    (ρ : s.R → Color) (h : Root ((drawingData s).patch p) (fun i j => (drawingData s).mark p i j = true) ρ) :
    s.patch.Rooted ρ := by
  let D := drawingData s
  obtain ⟨base, good, paths⟩ := h
  simp only [coversLabels,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true,
    beq_iff_eq] at coversAll
  obtain ⟨⟨inRange, surj⟩, uniq⟩ := coversAll
  let f : p.V → s.X := fun x => ⟨p.label x,inRange x (p.cover x)⟩
  have onto : ∀ i : s.X, ∃ x, f x = i := by
    intro i
    obtain ⟨x,_,hx⟩ := surj i.val (List.mem_range.mpr i.isLt)
    exact ⟨x,Fin.ext hx⟩
  let g : s.X → p.V := fun i => Classical.choose (onto i)
  have fg : ∀ i, f (g i) = i := fun i => Classical.choose_spec (onto i)
  have gf : ∀ x, g (f x) = x := by
    intro x
    have h := uniq (g (f x)) (p.cover _) x (p.cover x)
    have e : p.label (g (f x)) = p.label x := congrArg Fin.val (fg (f x))
    simpa [e] using h
  have edgesTo : ∀ a b, D.mark p a b = true → s.patch.inner (f a) (f b) := by
    intro a b ed
    simp only [Input.mark,Input.edge,Bool.and_eq_true,Bool.or_eq_true] at ed
    refine ⟨?_,?_⟩
    · change p.label a ≠ p.label b
      simpa using ed.1.1
    · change s.xx (p.label a) (p.label b) = true
      rcases ed.1.2 with h | h
      · exact h
      · simpa [Drawing.xx, edge,Nat.min_comm,Nat.max_comm,D,drawingData] using h
  have edgesAt : ∀ x y, s.patch.inner x y → (D.patch p).inner (g x) (g y) := by
    intro x y ed
    have fx : p.label (g x) = x.val := congrArg Fin.val (fg x)
    have fy : p.label (g y) = y.val := congrArg Fin.val (fg y)
    change (D.edge (p.label (g x)) (p.label (g y))) = true
    simp [Input.edge, fx, fy, ed.1, D, drawingData, ed.2]
  have crossAt : ∀ x r, s.patch.cross x r → (D.patch p).cross (g x) r := by
    intro x r hc
    have fx : p.label (g x) = x.val := congrArg Fin.val (fg x)
    change r ∈ s.ringNeighbors (p.label (g x))
    simpa [fx, Drawing.patch] using hc
  refine ⟨base ∘ g, ⟨fun x y ed => good.1 (g x) (g y) (edgesAt x y ed),
      fun x r ed => good.2 (g x) r (crossAt x r ed)⟩, ?_⟩
  intro a
  have pth := (paths (a ∘ f)).map (fun b => b ∘ g) (E' := s.patch.Down ρ) (by
    intro u v h
    exact ⟨moveRename f g gf fg edgesTo h.1,
      fun x y ed eq => h.2.1 (g x) (g y) (edgesAt x y ed) eq,
      fun x r ed eq => h.2.2 (g x) r (crossAt x r ed) eq⟩)
  simpa only [Function.comp_def,fg] using pth

theorem plan_root (s : Drawing) (p : Plan) (coversAll : coversLabels s p = true)
    (valid : (drawingData s).check p = true) (ρ : s.R → Color) : s.patch.Rooted ρ :=
  transport_root s p coversAll ρ ((drawingData s).sound p valid ρ)

theorem root_of_prefix (s : Drawing) (p : Plan) (labels : coversLabels s p = true)
    (ok : (drawingData s).checkPrefix p = true) (ρ : s.R → Color)
    (h : Root ((drawingData s).patch (Input.terminal p)) (fun i j => (drawingData s).mark (Input.terminal p) i j = true) ρ) :
    s.patch.Rooted ρ :=
  transport_root s p labels ρ ((drawingData s).prefix_sound p ok ρ h)

theorem reducible_of_plan (spec : Nat × List Nat) (inCatalog : spec ∈ Discharging.catalog)
    (p : Plan) (labels : coversLabels (build spec) p = true)
    (valid : (drawingData (build spec)).check p = true) : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted (plan_root (build spec) p labels valid) (allBridges spec inCatalog)
end Recolor.Peel
