import unavoidability.ShortCycles

open FourColor Equiv Equiv.Perm
namespace Recolor.Separation
section Lists
variable {V W : Type*} {adj : V → V → Prop}

private theorem chain_uniform (f : V → W) (l : List V) (hc : l.IsChain adj)
    (step : ∀ x ∈ l, ∀ y ∈ l, adj x y → f x = f y) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have hchain := List.isChain_cons_cons.mp hc
      have hab := step a (by simp) b (by simp) hchain.1
      have htail := ih hchain.2 (fun x hx y hy => step x (by simp [hx]) y (by simp [hy]))
      intro x hx y hy
      rcases List.mem_cons.mp hx with hxa | hxt <;> rcases List.mem_cons.mp hy with hya | hyt
      · rw [hxa,hya]
      · rw [hxa]; exact hab.trans (htail b List.mem_cons_self y hyt)
      · rw [hya]; exact (htail x hxt b List.mem_cons_self).trans hab.symm
      · exact htail x hxt y hyt

/-- Deleting two different entries of a cyclic list leaves at most two
    connected arcs: among three labels constant along off-endpoint edges, two
    must coincide. -/
theorem two_arc_labels (l : List V) (nd : l.Nodup) (chain : IsCyclicChain adj l)
    {a b : V} (ha : a ∈ l) (hb : b ∈ l) (ab : a ≠ b) (f : V → W)
    (step : ∀ u ∈ l, u ≠ a → u ≠ b → ∀ v ∈ l, v ≠ a → v ≠ b → adj u v → f u = f v)
    (x y z : V) (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l)
    (nx : x ≠ a ∧ x ≠ b) (ny : y ≠ a ∧ y ≠ b) (nz : z ≠ a ∧ z ≠ b) :
    f x = f y ∨ f y = f z ∨ f x = f z := by
  classical
  obtain ⟨p,q,-,-,n,hs⟩ := exists_arc_split nd ha hb ab
  have hm (w : V) : w ∈ l ↔ w = a ∨ w ∈ p ∨ w = b ∨ w ∈ q := by
    rw [← List.mem_rotate (n := n), hs]
    simp only [List.mem_append, List.mem_cons]
    tauto
  have hsnd : ((a::p)++(b::q)).Nodup := hs ▸ (List.nodup_rotate.mpr nd)
  have hd := List.nodup_append.mp hsnd
  have hp (w : V) (hw : w ∈ p) : w ∈ l ∧ w ≠ a ∧ w ≠ b := by
    refine ⟨(hm _).mpr (.inr (.inl hw)), fun eq => (List.nodup_cons.mp hd.1).1 (eq ▸ hw), ?_⟩
    intro eq
    exact hd.2.2 w (List.mem_cons_of_mem _ hw) b List.mem_cons_self eq
  have hq (w : V) (hw : w ∈ q) : w ∈ l ∧ w ≠ a ∧ w ≠ b := by
    refine ⟨(hm _).mpr (.inr (.inr (.inr hw))), ?_, fun eq => (List.nodup_cons.mp hd.2.1).1 (eq ▸ hw)⟩
    intro eq
    exact hd.2.2 a List.mem_cons_self w (List.mem_cons_of_mem _ hw) eq.symm
  have hs' : IsCyclicChain adj ((a::p)++(b::q)) := hs ▸ (isCyclicChain_rotate.mpr chain)
  have cp : p.IsChain adj := hs'.isChain.left_of_append.tail
  have cq : q.IsChain adj := hs'.isChain.right_of_append.tail
  have unif (s : List V) (c : s.IsChain adj) (good : ∀ w ∈ s, w ∈ l ∧ w ≠ a ∧ w ≠ b) :
      ∀ x ∈ s, ∀ y ∈ s, f x = f y :=
    chain_uniform f s c (fun u hu v hv => step u (good _ hu).1 (good _ hu).2.1 (good _ hu).2.2
      v (good _ hv).1 (good _ hv).2.1 (good _ hv).2.2)
  have lane {w : V} (hw : w ∈ l) (nw : w ≠ a ∧ w ≠ b) : w ∈ p ∨ w ∈ q := by
    rcases (hm w).mp hw with ha | hp | hb | hq
    exacts [False.elim (nw.1 ha), .inl hp, False.elim (nw.2 hb), .inr hq]
  rcases lane hx nx with xp | xq <;> rcases lane hy ny with yp | yq <;> rcases lane hz nz with zp | zq
  all_goals first | exact .inl (unif p cp hp _ xp _ yp) | exact .inl (unif q cq hq _ xq _ yq) |
    exact .inr (.inl (unif p cp hp _ yp _ zp)) | exact .inr (.inl (unif q cq hq _ yq _ zq)) |
    exact .inr (.inr (unif p cp hp _ xp _ zp)) | exact .inr (.inr (unif q cq hq _ xq _ zq))

end Lists

/-- Cyclic links of a simple triangulation, without any conditions on the
    induced subgraph of the neighbours beyond their cyclic adjacencies. -/
structure CyclicLinks (V : Type*) (adj : V → V → Prop) where
  ring : V → List V
  nodup : ∀ v, (ring v).Nodup
  links : ∀ v, IsCyclicChain adj (ring v)
  complete : ∀ v w, w ∈ ring v ↔ adj v w

section Connect
variable {V : Type*} {adj : V → V → Prop} (sym : ∀ {u v}, adj u v → adj v u)
    (R : CyclicLinks V adj) {vs : List V} {I O : Set V}

include sym R

private theorem frontier_uniform (parts : ∀ x, (x ∈ I ∨ x ∈ O) ↔ x ∉ vs)
    (disj : Disjoint I O) (sep : ∀ ⦃u v⦄, u ∈ I → v ∈ O → ¬adj u v)
    (outer : ∀ v ∈ vs, ∃ z ∈ O, adj v z)
    (two : ∀ v ∈ vs, ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b ∧ adj v a ∧ adj v b ∧
      ∀ w ∈ vs, adj v w → w = a ∨ w = b)
    (P : V → Prop) (stable : ∀ u ∈ I, ∀ v ∈ I, adj u v → (P u ↔ P v))
    (v : V) (hv : v ∈ vs) : ∀ x ∈ I, adj v x → ∀ y ∈ I, adj v y → (P x ↔ P y) := by
  classical
  let tag := fun w : V => if w ∈ I then some (P w) else none
  obtain ⟨a,ha,b,hb,ab,ea,eb,pair⟩ := two v hv
  obtain ⟨z,hz,ez⟩ := outer v hv
  have off (u : V) (hu : u ∈ R.ring v) (n1 : u ≠ a) (n2 : u ≠ b) : u ∉ vs :=
    fun hr => (pair u hr ((R.complete _ _).mp hu)).elim n1 n2
  have notI (w : V) (h : w ∈ O) : w ∉ I := fun h' => Set.disjoint_left.mp disj h' h
  have same {u w : V} (hu : u ∉ vs) (hw : w ∉ vs) (e : adj u w) : tag u = tag w := by
    rcases (parts _).mpr hu with hui | huo <;> rcases (parts _).mpr hw with hwi | hwo
    · simp [tag,hui,hwi,propext (stable _ hui _ hwi e)]
    · exact False.elim (sep hui hwo e)
    · exact False.elim (sep hwi huo (sym e))
    · simp [tag,notI _ huo,notI _ hwo]
  have ne {w : V} (hw : w ∉ vs) : w ≠ a ∧ w ≠ b :=
    ⟨fun e => hw (e ▸ ha), fun e => hw (e ▸ hb)⟩
  intro x hx ex y hy ey
  have val := two_arc_labels _ (R.nodup v) (R.links v) ((R.complete _ _).mpr ea) ((R.complete _ _).mpr eb) ab tag
    (fun u hu h1 h2 w hw h3 h4 => same (off _ hu h1 h2) (off _ hw h3 h4))
    x y z ((R.complete _ _).mpr ex) ((R.complete _ _).mpr ey) ((R.complete _ _).mpr ez)
    (ne ((parts _).mp (.inl hx))) (ne ((parts _).mp (.inl hy))) (ne ((parts _).mp (.inr hz)))
  simpa [tag,hx,hy,notI _ hz] using val

/-- If the entire graph is connected, the sides of a chordless ring whose
    consecutive edges have inside triangle neighbours are connected in the
    graph induced by that side. -/
theorem connected_side (global : ∀ a b, Relation.ReflTransGen adj a b)
    (nonempty : vs ≠ []) (parts : ∀ x, (x ∈ I ∨ x ∈ O) ↔ x ∉ vs)
    (disj : Disjoint I O) (sep : ∀ ⦃u v⦄, u ∈ I → v ∈ O → ¬adj u v)
    (outer : ∀ v ∈ vs, ∃ z ∈ O, adj v z)
    (inner : ∀ v ∈ vs, ∃ z ∈ I, adj v z)
    (two : ∀ v ∈ vs, ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b ∧ adj v a ∧ adj v b ∧
      ∀ w ∈ vs, adj v w → w = a ∨ w = b)
    (joints : vs.IsChain fun a b => ∃ w ∈ I, adj a w ∧ adj b w) :
    ∀ x ∈ I, ∀ y ∈ I, Relation.ReflTransGen (fun a b => a ∈ I ∧ b ∈ I ∧ adj a b) x y := by
  classical
  intro x hx y hy
  let P := Relation.ReflTransGen (fun a b : V => a ∈ I ∧ b ∈ I ∧ adj a b) x
  have st : ∀ a ∈ I, ∀ b ∈ I, adj a b → (P a ↔ P b) :=
    fun a ha b hb e => ⟨fun p => p.tail ⟨ha,hb,e⟩, fun p => p.tail ⟨hb,ha,sym e⟩⟩
  have loc := frontier_uniform sym R parts disj sep outer two P st
  let property := fun a => ∃ w ∈ I, adj a w ∧ P w
  have const := chain_uniform property vs joints (by
    intro u hu v hv ⟨w,hw,eu,ev⟩
    apply propext
    constructor
    · rintro ⟨a,ha,ea,pa⟩; exact ⟨w,hw,ev,(loc _ hu _ ha ea _ hw eu).mp pa⟩
    · rintro ⟨a,ha,ea,pa⟩; exact ⟨w,hw,eu,(loc _ hv _ ha ea _ hw ev).mp pa⟩)
  let b := vs.head nonempty
  have hb : b ∈ vs := List.head_mem nonempty
  have bd (a : V) (ha : a ∈ vs) (w : V) (hw : w ∈ I) (e : adj a w) : P w ↔ property b := by
    rw [← const _ ha _ hb]
    exact ⟨fun p => ⟨w,hw,e,p⟩, fun ⟨z,hz,ez,pz⟩ => (loc _ ha _ hz ez _ hw e).mp pz⟩
  have reach (z : V) (hz : z ∈ I) : P z ↔ property b := by
    have walk := global b z
    induction walk with
    | refl => exact False.elim ((parts _).mp (.inl hz) hb)
    | @tail a c _w e ih =>
      by_cases ha : a ∈ I
      · exact (st a ha c hz e).symm.trans (ih ha)
      · by_cases hac : a ∈ vs
        · exact bd a hac c hz e
        · exact False.elim (sep hz (((parts a).mpr hac).resolve_left ha) (sym e))
  exact (reach y hy).mpr ((reach x hx).mp .refl)

end Connect
end Recolor.Separation
