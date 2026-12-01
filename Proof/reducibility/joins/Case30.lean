import reducibility.layers.Case30Primary
import reducibility.layers.Case30Bad00
import reducibility.layers.Case30Bad01
import reducibility.layers.Case30Bad02
import reducibility.layers.Case30Bad03
import reducibility.layers.Case30Bad04
import reducibility.layers.Case30Bad05
import certificates.terminal.Case30P0
import certificates.terminal.Case30P2

namespace Recolor.Peel.Joins.Case30
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (7,[6,5,6,6,6])

def plan0 : Plan := (.step [2] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)] (.step [1] [(0,1),(0,3),(4,5)] (.base [0,3,4,5] [(4,5)])))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 4, ((drawingData (build spec)).patch (.base [0,3,4,5] [(4,5)])).inner i j → case30_p0_adj i j = true := by
  change ∀ i j : Fin 4, (drawingData (build spec)).edge ([0,3,4,5] : List Nat)[i] ([0,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 4, case30_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,3,4,5] [(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => !(case30_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,3,4,5] [(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case30_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case30_p0_win k hk).root _ _ ρ π adj0 mark0 h)

def plan2 : Plan := (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)])
private theorem prefix2 : (drawingData (build spec)).checkPrefix plan2 = true := by decide +kernel
private theorem labels2 : coversLabels (build spec) plan2 = true := by decide +kernel
private theorem adj2 : ∀ i j : Fin 6, ((drawingData (build spec)).patch (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)])).inner i j → case30_p2_adj i j = true := by
  change ∀ i j : Fin 6, (drawingData (build spec)).edge ([0,1,2,3,4,5] : List Nat)[i] ([0,1,2,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark2 : ∀ i j : Fin 6, case30_p2_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 6).all (fun i => (List.finRange 6).all (fun j => !(case30_p2_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted2 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case30_p2_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan2 labels2 prefix2 ρ ((case30_p2_win k hk).root _ _ ρ π adj2 mark2 h)

private theorem exception0 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [0,0,6,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [0,0,6,8,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case30Bad00.outs Layers.Cert.Case30Bad00.finalRoutes Layers.Cert.Case30Bad00.stages Layers.Cert.Case30Bad00.valid
  exact rooted2 ρ k hk τ bound

private theorem exception1 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [0,0,8,14,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [0,0,8,14,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case30Bad01.outs Layers.Cert.Case30Bad01.finalRoutes Layers.Cert.Case30Bad01.stages Layers.Cert.Case30Bad01.valid
  exact rooted2 ρ k hk τ bound

private theorem exception2 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [0,2,8,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [0,2,8,8,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case30Bad02.outs Layers.Cert.Case30Bad02.finalRoutes Layers.Cert.Case30Bad02.stages Layers.Cert.Case30Bad02.valid
  exact rooted2 ρ k hk τ bound

private theorem exception3 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [0,2,8,12,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [0,2,8,12,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case30Bad03.outs Layers.Cert.Case30Bad03.finalRoutes Layers.Cert.Case30Bad03.stages Layers.Cert.Case30Bad03.valid
  exact rooted2 ρ k hk τ bound

private theorem exception4 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [0,6,8,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [0,6,8,8,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case30Bad04.outs Layers.Cert.Case30Bad04.finalRoutes Layers.Cert.Case30Bad04.stages Layers.Cert.Case30Bad04.valid
  exact rooted2 ρ k hk τ bound

private theorem exception5 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,3,4,5] [2,4,8,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,3,4,5] [2,4,8,8,15,15] [0,1,2,3,4,5] ρ π h Layers.Cert.Case30Bad05.outs Layers.Cert.Case30Bad05.finalRoutes Layers.Cert.Case30Bad05.stages Layers.Cert.Case30Bad05.valid
  exact rooted2 ρ k hk τ bound

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,3,4,5] ρ Layers.Cert.Case30Primary.outs Layers.Cert.Case30Primary.finalRoutes Layers.Cert.Case30Primary.stages Layers.Cert.Case30Primary.valid
  change k ∈ case30_p0_keys ++ [[0,0,6,8,15,15],[0,0,8,14,15,15],[0,2,8,8,15,15],[0,2,8,12,15,15],[0,6,8,8,15,15],[2,4,8,8,15,15]] at hk
  rcases List.mem_append.mp hk with yes | no
  · exact rooted0 ρ k yes π bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    rcases no with eq | eq | eq | eq | eq | eq
    · subst k; exact exception0 ρ π bound
    · subst k; exact exception1 ρ π bound
    · subst k; exact exception2 ρ π bound
    · subst k; exact exception3 ρ π bound
    · subst k; exact exception4 ρ π bound
    · subst k; exact exception5 ρ π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case30
