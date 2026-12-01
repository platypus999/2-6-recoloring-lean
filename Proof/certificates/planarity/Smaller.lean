import certificates.planarity.Contraction
import certificates.planarity.Dense
import unavoidability.LowEdges

open FourColor Recolor.Separation
namespace Recolor.SphereGraph

/-- Contract a primal edge with exactly two common neighbours. The resulting
sphere has one fewer primal vertex and preserves every old edge avoiding the
deleted endpoint, including the edges incident to the surviving endpoint. -/
theorem smaller (H : Host) (large : 3 < Nat.card H.V) {u v : H.V}
    (uv : H.adj u v) (safe : Nat.card {w // H.adj u w ∧ H.adj v w} = 2) :
    ∃ K : Host, ∃ f : {w : H.V // w ≠ u} ≃ K.V, Nat.card K.V < Nat.card H.V ∧
      ∀ {a b : {w : H.V // w ≠ u}}, H.adj a b → K.adj (f a) (f b) := by
  classical
  let S := simpleGraph H.G H.spherical.base.base.plain H.loopless
  let C := contracted S v u
  have vu : S.Adj v u := adjacent_symm H.G H.spherical.base.base.plain uv
  have common : Nat.card (Common S v u) = 2 := by
    exact (Nat.card_congr (Equiv.subtypeEquivRight (fun w => and_comm))).trans safe
  have old : ∀ z, 3 ≤ Nat.card {w // S.Adj z w} :=
    neighbor_three_of_card H.G H.spherical H.loopless H.simple large
  have count₀ : 6 * Nat.card H.V = Nat.card S.Dart + 12 := by
    rw [←Nat.card_congr (darts H.G H.spherical.base.base.plain H.loopless H.simple)]
    exact (Hypermap.cubic_Euler H.spherical.base.base.plain H.spherical.base.base.cubic
      H.spherical.base.connected).mp H.spherical.planar
  have count₁ := survivor_count u
  have count₂ := contract_dart_count S v u vu common
  have dense : 6 * Nat.card (Surviving u) ≤ Nat.card C.Dart + 12 := by
    change Nat.card S.Dart ≤ Nat.card C.Dart + 6 at count₂
    omega
  obtain ⟨M⟩ := contracted_planar S v u old
    (isPlanar H.G H.spherical.base.base.plain H.loopless H.simple H.spherical.planar) vu
  haveI : Nonempty (Surviving u) := ⟨⟨v,vu.ne⟩⟩
  obtain ⟨K,e,h⟩ := denseHost M (two_neighbors S v u old) dense
  exact ⟨K,e,by rw [←Nat.card_congr e]; omega,fun edge => h (keep_adj S v u edge)⟩

end Recolor.SphereGraph
