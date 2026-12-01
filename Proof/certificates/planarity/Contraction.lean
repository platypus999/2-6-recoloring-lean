import certificates.planarity.SphereGraph
import LeanPool.K5MinorFreeChoosability.Wagner.Contract

open LeanPool.K5MinorFreeChoosability
namespace Recolor.SphereGraph

variable {V : Type} [Finite V] (S : SimpleGraph V) (x y : V)

abbrev Surviving (y : V) := {v : V // v ≠ y}

def contracted : SimpleGraph (Surviving y) :=
  (contractGraph S x y).comap Subtype.val

theorem keep_adj {u v : Surviving y} (h : S.Adj u v) : (contracted S x y).Adj u v :=
  ⟨h.ne,u.property,v.property,Or.inl h⟩

theorem survivor_count : Nat.card (Surviving y) + 1 = Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  haveI : Nonempty V := ⟨y⟩
  have h : 0 < Fintype.card V := Fintype.card_pos
  change Nat.card {v : V // ¬ v = y} + 1 = _
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  omega

theorem two_neighbors (old : ∀ v, 3 ≤ Nat.card {u // S.Adj v u}) (v : Surviving y) :
    2 ≤ Nat.card {u // (contracted S x y).Adj v u} := by
  classical
  let A := {u // S.Adj v.val u}
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite A
  have small : Nat.card {u : A // u.val = y} ≤ 1 := by
    apply Finite.card_le_one_iff_subsingleton.mpr
    exact ⟨fun a b => Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
  have inc : Nat.card {u : A // u.val ≠ y} ≤ Nat.card {u // (contracted S x y).Adj v u} :=
    Nat.card_le_card_of_injective
      (fun u => ⟨⟨u.val.val,u.property⟩,keep_adj S x y u.val.property⟩)
      (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : {u // (contracted S x y).Adj v u} => z.val.val) h)))
  have large : 3 ≤ Nat.card A := old v
  change Nat.card {u : A // ¬u.val = y} ≤ _ at inc
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl] at small large inc
  rw [Nat.card_eq_fintype_card]
  omega

private theorem has_neighbor (old : ∀ v, 3 ≤ Nat.card {u // S.Adj v u}) (v : Surviving y) :
    ∃ w, (contracted S x y).Adj v w := by
  have h := two_neighbors S x y old v
  obtain ⟨⟨w,e⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {u // (contracted S x y).Adj v u} by omega)).1
  exact ⟨w,e⟩

theorem contracted_planar (old : ∀ v, 3 ≤ Nat.card {u // S.Adj v u}) (plane : IsPlanar S) (xy : S.Adj x y) :
    IsPlanar (contracted S x y) := by
  classical
  apply plane.of_isMinor
  apply isMinor_of_isMinor_contractGraph (has_neighbor S x y old) xy
  exact ⟨{
    branch := fun w => {w.val}
    branch_nonempty := fun _ => Finset.singleton_nonempty _
    branch_connected := fun w => by
      rw [←connSet_iff_induce_connected]
      simpa using connSet_singleton (contractGraph S x y) w.val
    branch_disjoint := fun w w' h => by
      simpa using fun e => h (Subtype.ext e)
    branch_adjacent := fun w w' h => ⟨w.val,by simp,w'.val,by simp,h⟩
  }⟩

abbrev Common := {v // S.Adj x v ∧ S.Adj y v}

theorem contract_dart_count (xy : S.Adj x y) (safe : Nat.card (Common S x y) = 2) :
    Nat.card S.Dart ≤ Nat.card (contracted S x y).Dart + 6 := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite (Surviving y)
  let C := contracted S x y
  let B := Unit ⊕ Common S x y
  let val : B → V := Sum.elim (fun _ => x) Subtype.val
  let decode : (C.Dart ⊕ (Bool × B)) → V × V := Sum.elim
    (fun d => if S.Adj d.fst.val d.snd.val then (d.fst.val,d.snd.val)
      else if d.fst.val = x then (y,d.snd.val) else (d.fst.val,y))
    (fun t => if t.1 then (y,val t.2) else (val t.2,y))
  have pre (d : S.Dart) : ∃ i, decode i = d.toProd := by
    obtain ⟨⟨a,b⟩,e⟩ := d
    change ∃ i, decode i = (a,b)
    by_cases ay : a = y
    · subst a
      by_cases bx : b = x
      · subst b; exact ⟨.inr (true,.inl ()),rfl⟩
      by_cases h : S.Adj x b
      · exact ⟨.inr (true,.inr ⟨b,h,e⟩),rfl⟩
      let d' : C.Dart := ⟨(⟨x,xy.ne⟩,⟨b,e.ne.symm⟩),(contractGraph_adj_x xy.ne).mpr ⟨bx,e.ne.symm,.inr e⟩⟩
      exact ⟨.inl d', by simp [decode,d',h]⟩
    by_cases by' : b = y
    · subst b
      by_cases ax : a = x
      · subst a; exact ⟨.inr (false,.inl ()),rfl⟩
      by_cases h : S.Adj a x
      · exact ⟨.inr (false,.inr ⟨a,h.symm,e.symm⟩),rfl⟩
      let d' : C.Dart := ⟨(⟨a,ay⟩,⟨x,xy.ne⟩),((contractGraph_adj_x xy.ne).mpr ⟨ax,ay,.inr e.symm⟩).symm⟩
      exact ⟨.inl d', by simp [decode,d',h,ax]⟩
    let d' : C.Dart := ⟨(⟨a,ay⟩,⟨b,by'⟩),keep_adj S x y e⟩
    exact ⟨.inl d', by simp [decode,d',e]⟩
  have bound : Nat.card S.Dart ≤ Nat.card (C.Dart ⊕ (Bool × B)) :=
    Nat.card_le_card_of_injective (fun d => (pre d).choose) (fun d e h =>
      SimpleGraph.Dart.ext _ _ ((pre d).choose_spec.symm.trans ((congrArg decode h).trans (pre e).choose_spec)))
  rw [Nat.card_eq_fintype_card] at safe
  simpa [B,C,Nat.card_sum,Nat.card_prod,safe] using bound

end Recolor.SphereGraph
