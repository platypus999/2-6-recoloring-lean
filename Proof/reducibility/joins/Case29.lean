import reducibility.layers.Case29Primary
import reducibility.layers.Case29Bad00
import certificates.terminal.Case29P0
import certificates.terminal.Case29P3

namespace Recolor.Peel.Joins.Case29
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (7,[5,6,6,5,6])

def plan0 : Plan := (.step [4] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)] (.step [5] [(0,3),(0,5),(1,2)] (.base [0,1,2,3] [(1,2)])))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 4, ((drawingData (build spec)).patch (.base [0,1,2,3] [(1,2)])).inner i j → case29_p0_adj i j = true := by
  change ∀ i j : Fin 4, (drawingData (build spec)).edge ([0,1,2,3] : List Nat)[i] ([0,1,2,3] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 4, case29_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3] [(1,2)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => !(case29_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3] [(1,2)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case29_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case29_p0_win k hk).root _ _ ρ π adj0 mark0 h)

def plan3 : Plan := (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)])
private theorem prefix3 : (drawingData (build spec)).checkPrefix plan3 = true := by decide +kernel
private theorem labels3 : coversLabels (build spec) plan3 = true := by decide +kernel
private theorem adj3 : ∀ i j : Fin 6, ((drawingData (build spec)).patch (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)])).inner i j → case29_p3_adj i j = true := by
  change ∀ i j : Fin 6, (drawingData (build spec)).edge ([0,1,2,3,4,5] : List Nat)[i] ([0,1,2,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark3 : ∀ i j : Fin 6, case29_p3_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 6).all (fun i => (List.finRange 6).all (fun j => !(case29_p3_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted3 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case29_p3_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan3 labels3 prefix3 ρ ((case29_p3_win k hk).root _ _ ρ π adj3 mark3 h)

private theorem exception0 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] [0,0,2,12,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,1,2,3] [0,0,2,12,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case29Bad00.outs Layers.Cert.Case29Bad00.finalRoutes Layers.Cert.Case29Bad00.stages Layers.Cert.Case29Bad00.valid
  exact rooted3 ρ k hk τ bound

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,1,2,3] ρ Layers.Cert.Case29Primary.outs Layers.Cert.Case29Primary.finalRoutes Layers.Cert.Case29Primary.stages Layers.Cert.Case29Primary.valid
  change k ∈ case29_p0_keys ++ [[0,0,2,12,15,15]] at hk
  rcases List.mem_append.mp hk with yes | no
  · exact rooted0 ρ k yes π bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    subst k
    exact exception0 ρ π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case29
