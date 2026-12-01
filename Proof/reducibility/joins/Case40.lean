import reducibility.layers.Case40Primary
import reducibility.layers.Case40Bad00
import certificates.terminal.Case40P0
import certificates.terminal.Case40P1

namespace Recolor.Peel.Joins.Case40
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (8,[5,6,5,6,5,6])

def plan0 : Plan := (.step [5] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6)] (.step [6] [(0,4),(0,6),(1,2),(2,3)] (.base [0,1,2,3,4] [(1,2),(2,3)])))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 5, ((drawingData (build spec)).patch (.base [0,1,2,3,4] [(1,2),(2,3)])).inner i j → case40_p0_adj i j = true := by
  change ∀ i j : Fin 5, (drawingData (build spec)).edge ([0,1,2,3,4] : List Nat)[i] ([0,1,2,3,4] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 5, case40_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3,4] [(1,2),(2,3)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 5).all (fun i => (List.finRange 5).all (fun j => !(case40_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3,4] [(1,2),(2,3)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case40_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case40_p0_win k hk).root _ _ ρ π adj0 mark0 h)

def plan1 : Plan := (.base [0,1,2,3,4,5,6] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6)])
private theorem prefix1 : (drawingData (build spec)).checkPrefix plan1 = true := by decide +kernel
private theorem labels1 : coversLabels (build spec) plan1 = true := by decide +kernel
private theorem adj1 : ∀ i j : Fin 7, ((drawingData (build spec)).patch (.base [0,1,2,3,4,5,6] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6)])).inner i j → case40_p1_adj i j = true := by
  change ∀ i j : Fin 7, (drawingData (build spec)).edge ([0,1,2,3,4,5,6] : List Nat)[i] ([0,1,2,3,4,5,6] : List Nat)[j] = true → _
  decide +kernel
private theorem mark1 : ∀ i j : Fin 7, case40_p1_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3,4,5,6] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 7).all (fun i => (List.finRange 7).all (fun j => !(case40_p1_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3,4,5,6] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted1 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case40_p1_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4,5,6] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan1 labels1 prefix1 ρ ((case40_p1_win k hk).root _ _ ρ π adj1 mark1 h)

private theorem exception0 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4] [0,0,6,16,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,1,2,3,4] [0,0,6,16,31,31] [0,1,2,3,4,5,6] ρ π h Layers.Cert.Case40Bad00.outs Layers.Cert.Case40Bad00.finalRoutes Layers.Cert.Case40Bad00.stages Layers.Cert.Case40Bad00.valid
  exact rooted1 ρ k hk τ bound

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,1,2,3,4] ρ Layers.Cert.Case40Primary.outs Layers.Cert.Case40Primary.finalRoutes Layers.Cert.Case40Primary.stages Layers.Cert.Case40Primary.valid
  change k ∈ case40_p0_keys ++ [[0,0,6,16,31,31]] at hk
  rcases List.mem_append.mp hk with yes | no
  · exact rooted0 ρ k yes π bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    subst k
    exact exception0 ρ π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case40
