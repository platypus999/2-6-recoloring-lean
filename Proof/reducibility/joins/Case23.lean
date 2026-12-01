import reducibility.layers.Case23Primary
import certificates.terminal.Case23P0

namespace Recolor.Peel.Joins.Case23
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (7,[5,5,7,5,5])

def plan0 : Plan := (.step [1,2] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)] (.base [0,3,4,5] [(0,3),(3,4),(4,5)]))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 4, ((drawingData (build spec)).patch (.base [0,3,4,5] [(0,3),(3,4),(4,5)])).inner i j → case23_p0_adj i j = true := by
  change ∀ i j : Fin 4, (drawingData (build spec)).edge ([0,3,4,5] : List Nat)[i] ([0,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 4, case23_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,3,4,5] [(0,3),(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => !(case23_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,3,4,5] [(0,3),(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case23_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case23_p0_win k hk).root _ _ ρ π adj0 mark0 h)

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,3,4,5] ρ Layers.Cert.Case23Primary.outs Layers.Cert.Case23Primary.finalRoutes Layers.Cert.Case23Primary.stages Layers.Cert.Case23Primary.valid
  exact rooted0 ρ k hk π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case23
