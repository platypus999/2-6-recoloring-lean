import reducibility.layers.Case26Primary
import reducibility.layers.Case26Bad00
import certificates.terminal.Case26P0
import certificates.terminal.Case26P5

namespace Recolor.Peel.Joins.Case26
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (7,[5,5,0,5,7,5])

def plan0 : Plan := (.step [1,2] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(3,4),(4,5)] (.base [0,3,4,5] [(3,4),(4,5)]))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 4, ((drawingData (build spec)).patch (.base [0,3,4,5] [(3,4),(4,5)])).inner i j → case26_p0_adj i j = true := by
  change ∀ i j : Fin 4, (drawingData (build spec)).edge ([0,3,4,5] : List Nat)[i] ([0,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 4, case26_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,3,4,5] [(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => !(case26_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,3,4,5] [(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case26_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case26_p0_win k hk).root _ _ ρ π adj0 mark0 h)

def plan5 : Plan := (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(3,4),(4,5)])
private theorem prefix5 : (drawingData (build spec)).checkPrefix plan5 = true := by decide +kernel
private theorem labels5 : coversLabels (build spec) plan5 = true := by decide +kernel
private theorem adj5 : ∀ i j : Fin 6, ((drawingData (build spec)).patch (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(3,4),(4,5)])).inner i j → case26_p5_adj i j = true := by
  change ∀ i j : Fin 6, (drawingData (build spec)).edge ([0,1,2,3,4,5] : List Nat)[i] ([0,1,2,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark5 : ∀ i j : Fin 6, case26_p5_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 6).all (fun i => (List.finRange 6).all (fun j => !(case26_p5_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted5 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case26_p5_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan5 labels5 prefix5 ρ ((case26_p5_win k hk).root _ _ ρ π adj5 mark5 h)

private theorem exception0 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [0,0,6,12,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [0,0,6,12,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case26Bad00.outs Layers.Cert.Case26Bad00.finalRoutes Layers.Cert.Case26Bad00.stages Layers.Cert.Case26Bad00.valid
  exact rooted5 ρ k hk τ bound

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,3,4,5] ρ Layers.Cert.Case26Primary.outs Layers.Cert.Case26Primary.finalRoutes Layers.Cert.Case26Primary.stages Layers.Cert.Case26Primary.valid
  change k ∈ case26_p0_keys ++ [[0,0,6,12,15,15]] at hk
  rcases List.mem_append.mp hk with yes | no
  · exact rooted0 ρ k yes π bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    subst k
    exact exception0 ρ π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case26
