import certificates.planarity.SphereGraph
import ambient.Host
import LeanPool.K5MinorFreeChoosability.Planar.Examples

open Equiv Equiv.Perm FourColor
open Recolor.Separation
namespace Recolor.SphereGraph
open LeanPool.K5MinorFreeChoosability

private theorem uniform_classes {A : Type} [Finite A] (s : Setoid A) (k : Nat)
    (hl : ∀ a, k ≤ Nat.card {b // s a b}) (ht : k * numClasses s = Nat.card A)
    (a : A) : Nat.card {b // s a b} = k := by
  classical
  letI := Fintype.ofFinite A
  let fiber := fun q : Quotient s => (Finset.univ.filter fun b : A => Quotient.mk s b = q).card
  have hof (b : A) : fiber (Quotient.mk s b) = Nat.card {c // s b c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply congrArg Finset.card
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => s.symm (Quotient.exact h),fun h => Quotient.sound (s.symm h)⟩
  have lower : ∀ q : Quotient s, k ≤ fiber q := by
    intro q
    induction q using Quotient.inductionOn with | h b => rw [hof]; exact hl b
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s)
    (s := (Finset.univ : Finset A)) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have heq : (∑ _q : Quotient s, k) = ∑ q : Quotient s, fiber q := by
    change _ = ∑ q : Quotient s, (Finset.univ.filter fun b : A => Quotient.mk s b = q).card
    rw [←hsum]
    simpa [numClasses, Nat.card_eq_fintype_card, mul_comm] using ht
  have result := ((Finset.sum_eq_sum_iff_of_le (fun q _ => lower q)).mp heq) (Quotient.mk s a) (Finset.mem_univ _)
  exact (hof a).symm.trans result.symm

variable {V : Type} [Finite V] {S : SimpleGraph V} (M : PlaneMap S)

def dualMap : Hypermap S.Dart where
  edge := dartSymm S
  node := M.facePerm⁻¹
  face := M.rot
  node_face_edge := by rw [mul_assoc]; exact inv_mul_cancel _

def tails : Vertex (dualMap M) → V := Quotient.lift (fun d : S.Dart => d.fst)
  (fun _ _ eq => r_eq_of_sameCycle (r := id) (fun d => M.isRotationSystem.fst_apply d) eq)

theorem tails_injective : Function.Injective (tails M) := by
  intro p q
  induction p using Quotient.inductionOn with | h d =>
    induction q using Quotient.inductionOn with | h e =>
      exact fun h => Quotient.sound (M.isRotationSystem.sameCycle _ _ h)

noncomputable def vertices (h : ∀ v, ∃ w, S.Adj v w) : Vertex (dualMap M) ≃ V :=
  Equiv.ofBijective (tails M) ⟨tails_injective M,fun v => by
    obtain ⟨w,e⟩ := h v
    exact ⟨vertex _ (⟨(v,w),e⟩ : S.Dart),rfl⟩⟩

theorem vertices_adj (h : ∀ v, ∃ w, S.Adj v w) {u v : V} (e : S.Adj u v) :
    Adjacent (dualMap M) ((vertices M h).symm u) ((vertices M h).symm v) := by
  let d : S.Dart := ⟨(u,v),e⟩
  exact ⟨d, (vertices M h).eq_symm_apply.mpr rfl, (vertices M h).eq_symm_apply.mpr rfl⟩

include M in
theorem denseHost [Nonempty V] (deg : ∀ v, 2 ≤ Nat.card {w // S.Adj v w})
    (dense : 6*Nat.card V ≤ Nat.card S.Dart + 12) :
    ∃ H : Host, ∃ e : V ≃ H.V, ∀ {u v}, S.Adj u v → H.adj (e u) (e v) := by
  classical
  letI := Fintype.ofFinite V
  have nb (v : V) : ∃ w, S.Adj v w := by
    have hn := deg v
    obtain ⟨⟨w,hw⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {w // S.Adj v w} by omega)).1
    exact ⟨w,hw⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀,e₀⟩ := nb v₀
  haveI : Nonempty S.Dart := ⟨⟨(v₀,w₀),e₀⟩⟩
  have he := card_dart_eq_two_mul S
  have hv : LeanPool.K5MinorFreeChoosability.cycleCount M.rot = Nat.card V :=
    Nat.card_congr (vertices M nb)
  have hK := one_le_numComponents M.rot (dartSymm S)
  have h0 := M.eulerDefect_eq_zero
  have hφ : 3 * LeanPool.K5MinorFreeChoosability.cycleCount M.facePerm ≤ Nat.card S.Dart :=
    mul_numClasses_le _ 3 (three_le_card_face M.isRotationSystem deg)
  have hk : numComponents M.rot (dartSymm S) = 1 ∧
      3 * LeanPool.K5MinorFreeChoosability.cycleCount M.facePerm = Nat.card S.Dart := by
    unfold eulerDefect at h0
    change (_ : Int) - (LeanPool.K5MinorFreeChoosability.cycleCount M.facePerm : Nat) = _ at h0
    omega
  have sz := uniform_classes (SameCycle.setoid M.facePerm) 3
    (three_le_card_face M.isRotationSystem deg) hk.2
  have period (d : S.Dart) : M.facePerm (M.facePerm (M.facePerm d)) = d := by
    by_contra hn
    let φ := M.facePerm
    have n1 : φ d ≠ d := face_ne_self M.isRotationSystem d
    have n2 : φ (φ d) ≠ d := face_face_ne_self M.isRotationSystem deg d
    have n3 : φ (φ d) ≠ φ d := face_ne_self M.isRotationSystem (φ d)
    have n4 : φ (φ (φ d)) ≠ φ d := face_face_ne_self M.isRotationSystem deg (φ d)
    have n5 : φ (φ (φ d)) ≠ φ (φ d) := face_ne_self M.isRotationSystem (φ (φ d))
    have bound : 4 ≤ Nat.card {b // SameCycle φ d b} := by
      apply le_natCard_of_list [d,φ d,φ (φ d),φ (φ (φ d))]
      · simp [Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm hn,Ne.symm n4,Ne.symm n5, φ]
      · intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl|rfl|rfl|rfl
        · exact SameCycle.refl _ _
        · exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
        · exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _))
        · exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _)))
    have eq := sz d
    change Nat.card {b // SameCycle φ d b} = 3 at eq
    omega
  have plain : (dualMap M).Plain := ⟨SimpleGraph.Dart.symm_involutive,fun d e => d.adj.ne (congrArg (fun a : S.Dart => a.snd) e)⟩
  have cubic : (dualMap M).Cubic := by
    constructor
    · intro d _
      change M.facePerm.symm (M.facePerm.symm (M.facePerm.symm d)) = d
      apply M.facePerm.injective
      apply M.facePerm.injective
      apply M.facePerm.injective
      simpa using (period d).symm
    · intro d _ h
      change M.facePerm.symm d = d at h
      exact face_ne_self M.isRotationSystem d ((M.facePerm.symm_apply_eq.mp h).symm)
  have conn : (dualMap M).Connected := (components (dualMap M)).symm.trans hk.1
  have loopless : (dualMap M).Bridgeless := fun d h =>
    d.adj.ne (r_eq_of_sameCycle (r := id) (fun z => M.isRotationSystem.fst_apply z) h)
  have simple : SimpleEdges (dualMap M) := fun d e hu hv =>
    SimpleGraph.Dart.ext _ _ (Prod.ext (congrArg (tails M) hu) (congrArg (tails M) hv))
  let H : Host := ⟨S.Dart,inferInstance,dualMap M,⟨⟨⟨plain,cubic⟩,conn⟩,(planar_iff _).mpr M.eulerDefect_eq_zero⟩,loopless,simple⟩
  exact ⟨H,(vertices M nb).symm,fun e => vertices_adj M nb e⟩

end Recolor.SphereGraph
