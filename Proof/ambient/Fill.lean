import ambient.Minimal
import Region
import Tours

namespace Recolor.Separation
open Promotion Promotion.Graph
variable {V : Type} [Finite V] (B : Graph V)

def neighbors (v : V) : Set V := {w | B.adj v w}

/-- The degree of a hub is exactly the number of its neighbors. -/
theorem card_tour {turn n c} (t : B.Tour turn n c) : (neighbors B c).ncard = n := by
  let f : Fin n → neighbors B c := fun i => ⟨t.val i, t.edge i i.isLt⟩
  have inj : Function.Injective f := fun i j eq =>
    Fin.ext (t.injective _ _ i.isLt j.isLt (congrArg Subtype.val eq))
  have onto : Function.Surjective f := by
    intro w
    obtain ⟨j,hj,e⟩ := t.complete w.val w.property
    exact ⟨⟨j,hj⟩, Subtype.ext e⟩
  simpa [Set.ncard_eq_toFinset_card', Set.toFinset_card, Nat.card_eq_fintype_card] using
    (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

namespace Cut
variable {B} (C : Cut B.adj)

theorem hasInside : C.inner.Nonempty := by
  have hp : 0 < C.ring.length := by have := C.range; omega
  obtain ⟨w,h,_⟩ := C.touchesInner _ (List.getElem_mem (n:=0) hp)
  exact ⟨w,h⟩

theorem hasOutside : C.outer.Nonempty := (C.reverse B.sym).hasInside

theorem singleton_neighbors {w : V} (eq : C.inner = {w}) :
    ∀ x, B.adj w x ↔ x ∈ C.ring := by
  intro x
  have wi : w ∈ C.inner := by simp [eq]
  constructor
  · intro e
    rcases C.closure_of_neighbor wi (.inr e) with xi | xr
    · have xw : x = w := by simpa [eq] using xi
      subst x; exact False.elim (B.irr w e)
    · exact xr
  · intro mem
    obtain ⟨u,hi,e⟩ := C.touchesInner x mem
    have uw : u = w := by simpa [eq] using hi
    exact uw ▸ B.sym e

theorem singleton_degree {w : V} (eq : C.inner = {w}) : (neighbors B w).ncard = C.ring.length := by
  classical
  have hs : neighbors B w = (C.ring.toFinset : Set V) := by
    ext v; simpa [neighbors] using C.singleton_neighbors eq v
  rw [hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup C.nodup]

theorem outside_two (bad : C.Bad) (minDeg : ∀ v, 5 ≤ (neighbors B v).ncard) : 2 ≤ C.outer.ncard := by
  by_cases five : C.ring.length = 5
  · exact (bad.2.2 five).2
  have pos := C.hasOutside.ncard_pos
  by_contra! small
  obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp (by omega : C.outer.ncard = 1)
  have deg := (C.reverse B.sym).singleton_degree (w := w) hw
  change (neighbors B w).ncard = C.ring.length at deg
  have lim := C.range.2
  have low := minDeg w
  omega
end Cut

/-- The whole sphere when no bad cut exists, or a minimum bad side. -/
structure Family (B : Graph V) where
  accepts : Cut B.adj → Prop
  reverse : ∀ D, accepts D → accepts (D.reverse B.sym)

inductive Choice {B : Graph V} (F : Family B) where
  | whole (good : ∀ C : Cut B.adj, F.accepts C → ¬ C.Bad)
  | disk (C : Cut B.adj) (realized : F.accepts C) (bad : C.Bad)
      (smallest : ∀ D : Cut B.adj, F.accepts D → D.Bad → C.inner.ncard ≤ D.inner.ncard)

namespace Choice
variable {B} {F : Family B}

theorem exists_choice (F : Family B) : Nonempty (Choice F) := by
  classical
  by_cases h : ∃ C : Cut B.adj, F.accepts C ∧ C.Bad
  · have hex : ∃ n : Nat, ∃ D : Cut B.adj, F.accepts D ∧ D.Bad ∧ D.inner.ncard = n := by
      obtain ⟨D, r, b⟩ := h
      exact ⟨_, D, r, b, rfl⟩
    obtain ⟨C, r, b, hc⟩ := Nat.find_spec hex
    exact ⟨.disk C r b (fun D rd bd => hc ▸ Nat.find_min' hex ⟨D, rd, bd, rfl⟩)⟩
  · exact ⟨.whole (fun C r b => h ⟨C,r,b⟩)⟩

def inside : Choice F → V → Prop
  | .whole _, _ => True
  | .disk C _ _ _, v => v ∈ C.inner

def region : Choice F → V → Prop
  | .whole _, _ => True
  | .disk C _ _ _, v => C.closed v

def five (L : Choice F) (v : V) := L.inside v ∧ (neighbors B v).ncard = 5

theorem closed (L : Choice F) (w : V) (h : L.inside w) (v : V) (e : B.Close w v) :
    L.region v := by
  cases L with
  | whole => trivial
  | disk C _ _ _ => exact C.closure_of_neighbor h e

theorem no_bad (L : Choice F) (D : Cut B.adj) (rd : F.accepts D) (here : ∀ v ∈ D.ring, L.region v)
    (hit : ∃ v ∈ D.ring, L.inside v) : ¬ D.Bad := by
  cases L with
  | whole h => exact h D rd
  | disk C _ bad min =>
    intro b
    rcases C.smaller_side_with_outer D B.sym bad.2.1 here hit with ⟨i,_⟩ | ⟨o,_⟩
    · exact (Nat.not_lt_of_ge (min D rd b)) (Set.ncard_lt_ncard i)
    · exact (Nat.not_lt_of_ge (min (D.reverse B.sym) (F.reverse D rd) (D.reverse_bad B.sym b)))
        (Set.ncard_lt_ncard o)

theorem prohibit_short (L : Choice F) (D : Cut B.adj) (rd : F.accepts D) (here : ∀ v ∈ D.ring, L.region v)
    (hit : ∃ v ∈ D.ring, L.inside v) (short : D.ring.length < 5) : False :=
  L.no_bad D rd here hit ⟨D.hasInside, D.hasOutside, fun eq => by omega⟩

/-- The vertex alone inside a new pentagon really belongs to the old open
disk, so it has not been assigned a modified boundary degree. -/
theorem singleton_pentagon (L : Choice F) (minDeg : ∀ v, 5 ≤ (neighbors B v).ncard)
    (D : Cut B.adj) (rd : F.accepts D) (here : ∀ v ∈ D.ring, L.region v)
    (hit : ∃ v ∈ D.ring, L.inside v) (len : D.ring.length = 5) :
    ∃ w, L.five w ∧ ∀ x ∈ D.ring, B.adj w x := by
  have notBoth : ¬ (2 ≤ D.inner.ncard ∧ 2 ≤ D.outer.ncard) :=
    fun h => L.no_bad D rd here hit ⟨D.hasInside, D.hasOutside, fun _ => h⟩
  have witness (S : Cut B.adj) (small : S.inner.ncard < 2)
      (contained : ∀ v ∈ S.inner, L.inside v) (same : S.ring = D.ring) :
      ∃ w, L.five w ∧ ∀ x ∈ D.ring, B.adj w x := by
    have pos := S.hasInside.ncard_pos
    obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp (by omega : S.inner.ncard = 1)
    have hdeg := S.singleton_degree hw
    rw [same, len] at hdeg
    exact ⟨w, ⟨contained w (by simp [hw]), hdeg⟩,
      fun x hx => (S.singleton_neighbors hw x).mpr (same ▸ hx)⟩
  cases L with
  | whole good =>
    by_cases hi : 2 ≤ D.inner.ncard
    · exact witness (D.reverse B.sym) (by change D.outer.ncard < 2; omega) (by simp [inside]) rfl
    · exact witness D (by omega) (by simp [inside]) rfl
  | disk C _ bad min =>
    have enough := C.outside_two bad minDeg
    rcases C.smaller_side_with_outer D B.sym bad.2.1 here hit with ⟨i,o⟩ | ⟨o,i⟩
    · have go := Set.ncard_le_ncard o
      exact witness D (by omega) (fun _ hv => i.1 hv) rfl
    · have go := Set.ncard_le_ncard i
      exact witness (D.reverse B.sym) (by change D.outer.ncard < 2; omega) (fun _ hv => o.1 hv) rfl

end Choice
end Recolor.Separation
