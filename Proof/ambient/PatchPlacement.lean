import Decomposition
import Lemma22
import atlas.Parts

namespace Recolor.Separation
open FourColor
variable {D : Type} {G : Hypermap D} {q : Nat × List Nat}

theorem AppearsStrongly.placement (appear : AppearsStrongly G q) (mem : q ∈ Discharging.catalog) :
    ∃ L : Placement (Vertex G) (Catalog.build q).X (Catalog.build q).R,
      L.Fits (Catalog.build q).patch (Adjacent G) ∧
      ∃ f : (Catalog.build q).V → Vertex G, Function.Injective f ∧
        (∀ x y, Adjacent G (f x) (f y) ↔ (Catalog.build q).graph.adj x y) ∧
        (∀ i, L.inside i = f ((Catalog.build q).rawX i)) ∧
        (∀ x, (Catalog.atlas q).inner x = true → ∃ i, L.inside i = f x) ∧
        (∀ x, (Catalog.atlas q).inner x = true → ∀ v, Adjacent G (f x) v ↔
          ∃ y, (Catalog.build q).graph.adj x y ∧ f y = v) := by
  obtain ⟨f,inj,edges,full,_faces⟩ := appear.realization
  obtain ⟨hi,hr,dis,cover,mark,unmarked,xx,xr,rr⟩ := Catalog.parts_of_mem mem
  let L : Placement _ _ _ := ⟨f ∘ (Catalog.build q).rawX, f ∘ (Catalog.build q).rawR,
    fun _ _ e => hi _ _ (inj e),fun _ _ e => hr _ _ (inj e),fun i r e => dis i r (inj e)⟩
  refine ⟨L, ⟨fun i j e => .inl (xx i j ((edges _ _).mp e)),
    fun i r e => xr i r ((edges _ _).mp e),fun r t e => .inl (rr r t ((edges _ _).mp e)),?_⟩,
    f,inj,edges,fun _ => rfl,?_,full⟩
  · intro i o e
    obtain ⟨y,_,eq⟩ := (full _ (mark i) _).mp e
    rcases cover y with ⟨j,rfl⟩ | ⟨r,rfl⟩
    · exact o.2.1 j eq
    · exact o.2.2 r eq
  · intro x h
    rcases cover x with ⟨i,rfl⟩ | ⟨r,rfl⟩
    · exact ⟨i,rfl⟩
    · rw [unmarked] at h
      contradiction

end Recolor.Separation
