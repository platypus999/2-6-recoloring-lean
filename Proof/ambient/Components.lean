import Embedding
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Assemble paths on the connected components of a finite simple graph.
Vertices outside the component being processed keep their current colors. -/
namespace Recolor
variable {V : Type} (G : SimpleGraph V)

private noncomputable def withComponent (C : G.ConnectedComponent) (base : V → Color)
    (localColor : C → Color) (v : V) : Color := by
  classical
  exact if h : v ∈ C.supp then localColor ⟨v,h⟩ else base v

private theorem withComponent_proper (C : G.ConnectedComponent) {base : V → Color}
    (baseGood : Proper G.Adj base) {t : C → Color} (tGood : Proper C.toSimpleGraph.Adj t) :
    Proper G.Adj (withComponent G C base t) := by
  classical
  intro u v ed
  by_cases hu : u ∈ C.supp
  · have hv := (C.mem_supp_congr_adj ed).mp hu
    simpa only [withComponent,dif_pos hu,dif_pos hv] using
      tGood ⟨u,hu⟩ ⟨v,hv⟩ ed
  · have hv : v ∉ C.supp := fun h => hu ((C.mem_supp_congr_adj ed).mpr h)
    simpa only [withComponent,dif_neg hu,dif_neg hv] using baseGood u v ed

private theorem withComponent_within (C : G.ConnectedComponent) (base : V → Color)
    {u v : C → Color} (within : Within 2 u v) :
    Within 2 (withComponent G C base u) (withComponent G C base v) := by
  classical
  obtain ⟨change,len,fixed⟩ := within
  refine ⟨change.map Subtype.val,by simpa using len,?_⟩
  intro x outside
  by_cases hx : x ∈ C.supp
  · simpa only [withComponent,dif_pos hx] using
      fixed ⟨x,hx⟩ (fun h => outside (List.mem_map.mpr ⟨⟨x,hx⟩,h,rfl⟩))
  · simp [withComponent,hx]

private theorem componentPath (C : G.ConnectedComponent) (mix : Mixing C.toSimpleGraph.Adj)
    {a b : V → Color} (ga : Proper G.Adj a) (gb : Proper G.Adj b) :
    Path (GoodMove G.Adj) a (withComponent G C a (fun v => b v.val)) := by
  classical
  let start : C → Color := fun v => a v.val
  have pa : Proper C.toSimpleGraph.Adj start := fun v w e => ga v.val w.val e
  have pb : Proper C.toSimpleGraph.Adj (fun v => b v.val) := fun v w e => gb v.val w.val e
  have p := (mix _ _ pa pb).bindSteps (withComponent G C a) (fun {_ _} step =>
    restricted_of_within (withComponent_proper G C ga step.1) (withComponent_proper G C ga step.2.2)
      (withComponent_within G C a step.2.1.within))
  have eq : withComponent G C a start = a := by
    funext v
    by_cases h : v ∈ C.supp <;> simp [withComponent,h,start]
  rwa [eq] at p

/-- Connected components can be recolored consecutively, including isolated and
empty graphs. The ambient move relation uses actual edges for every swap. -/
theorem mixing_of_components [Finite V] (each : ∀ C : G.ConnectedComponent, Mixing C.toSimpleGraph.Adj) :
    Mixing G.Adj := by
  classical
  letI := Fintype.ofFinite G.ConnectedComponent
  intro a b ha hb
  have recolor : ∀ xs : List G.ConnectedComponent,
      ∃ t, Path (GoodMove G.Adj) a t ∧ Proper G.Adj t ∧ ∀ x, G.connectedComponentMk x ∈ xs → t x = b x := by
    intro xs
    induction xs with
    | nil => exact ⟨a,.nil _,ha,by simp⟩
    | cons C xs ih =>
      obtain ⟨t,path,good,done⟩ := ih
      let t' := withComponent G C t (fun v => b v.val)
      have localGood : Proper C.toSimpleGraph.Adj (fun v => b v.val) := fun v w e => hb v.val w.val e
      refine ⟨t',path.trans (componentPath G C (each C) good hb),withComponent_proper G C good localGood,?_⟩
      intro x mem
      by_cases belongs : x ∈ C.supp
      · simp [t',withComponent,belongs]
      · have neq : G.connectedComponentMk x ≠ C := belongs
        simpa [t',withComponent,belongs] using done x ((List.mem_cons.mp mem).resolve_left neq)
  obtain ⟨t,path,_,fixed⟩ := recolor Finset.univ.toList
  have eq : t = b := funext (fun x => fixed x (by simp))
  exact eq ▸ path

#print axioms mixing_of_components
end Recolor
