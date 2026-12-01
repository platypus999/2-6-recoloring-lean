import LeanPool.K5MinorFreeChoosability.Planar.Examples

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
namespace Recolor.SphereGraph

/-- The two sides of one edge can form an entire face only when both
endpoints have no other neighbours. A connected graph with such a face
therefore has at most two vertices. -/
theorem noTwoFace {V : Type} [Finite V] {S : SimpleGraph V} (M : PlaneMap S)
    (connected : S.Connected) (large : 3 ≤ Nat.card V) (d : S.Dart) :
    M.facePerm (M.facePerm d) ≠ d := by
  classical
  letI := Fintype.ofFinite V
  intro h
  let e := M.facePerm d
  have h1 : e.fst = d.snd := facePerm_fst M.isRotationSystem d
  have h2 : e.snd = d.fst := by
    have h' : (M.facePerm e).fst = e.snd := facePerm_fst M.isRotationSystem e
    rw [show M.facePerm e = d from h] at h'
    exact h'.symm
  have step : e = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
  have left : M.rot d = d := by
    have hh : M.facePerm d.symm = d := step ▸ h
    simpa [PlaneMap.facePerm_apply] using hh
  have right : M.rot d.symm = d.symm := step
  have unique (t : S.Dart) (ht : M.rot t = t) (v : V) (h : S.Adj t.fst v) : v = t.snd := by
    let z : S.Dart := ⟨(t.fst,v),h⟩
    have e := (M.isRotationSystem.sameCycle t z rfl).eq_of_left ht
    exact congrArg (fun k : S.Dart => k.snd) e.symm
  have close {u v : V} (hu : u = d.fst ∨ u = d.snd) (hv : S.Adj u v) :
      v = d.fst ∨ v = d.snd := by
    rcases hu with rfl|rfl
    · exact .inr (unique d left _ hv)
    · exact .inl (unique d.symm right _ hv)
  have walk {u v : V} (w : S.Walk u v) : (u = d.fst ∨ u = d.snd) → (v = d.fst ∨ v = d.snd) := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (close hu h)
  have bound : (Finset.univ : Finset V) ⊆ {d.fst,d.snd} := fun v _ => by
    have hv := walk (connected.preconnected d.fst v).some (.inl rfl)
    simpa using hv
  have hb := Finset.card_le_card bound
  simp [d.adj.ne] at hb
  rw [Nat.card_eq_fintype_card] at large; omega

end Recolor.SphereGraph
