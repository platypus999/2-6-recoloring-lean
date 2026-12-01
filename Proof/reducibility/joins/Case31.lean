import reducibility.layers.Case31Primary
import reducibility.layers.Case31Bad00
import reducibility.layers.Case31Bad01
import reducibility.layers.Case31Bad02
import reducibility.layers.Case31Bad03
import reducibility.layers.Case31Bad04
import reducibility.layers.Case31Bad05
import reducibility.layers.Case31Bad06
import reducibility.layers.Case31Bad07
import reducibility.layers.Case31Bad08
import reducibility.layers.Case31Bad09
import reducibility.layers.Case31Bad10
import reducibility.layers.Case31Bad11
import reducibility.layers.Case31Bad12
import reducibility.layers.Case31Bad13
import reducibility.layers.Case31Bad14
import reducibility.layers.Case31Bad15
import reducibility.layers.Case31Bad16
import reducibility.layers.Case31Bad17
import certificates.terminal.Case31P0
import certificates.terminal.Case31P1
import certificates.terminal.Case31P2

namespace Recolor.Peel.Joins.Case31
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (7,[5,7,5,6,6])

def plan0 : Plan := (.step [1] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)] (.base [0,2,3,4,5] [(0,2),(3,4),(4,5)]))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 5, ((drawingData (build spec)).patch (.base [0,2,3,4,5] [(0,2),(3,4),(4,5)])).inner i j → case31_p0_adj i j = true := by
  change ∀ i j : Fin 5, (drawingData (build spec)).edge ([0,2,3,4,5] : List Nat)[i] ([0,2,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 5, case31_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,2,3,4,5] [(0,2),(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 5).all (fun i => (List.finRange 5).all (fun j => !(case31_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,2,3,4,5] [(0,2),(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case31_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case31_p0_win k hk).root _ _ ρ π adj0 mark0 h)

def plan1 : Plan := (.step [3] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)] (.base [0,1,2,4,5] [(0,2),(0,4)]))
private theorem prefix1 : (drawingData (build spec)).checkPrefix plan1 = true := by decide +kernel
private theorem labels1 : coversLabels (build spec) plan1 = true := by decide +kernel
private theorem adj1 : ∀ i j : Fin 5, ((drawingData (build spec)).patch (.base [0,1,2,4,5] [(0,2),(0,4)])).inner i j → case31_p1_adj i j = true := by
  change ∀ i j : Fin 5, (drawingData (build spec)).edge ([0,1,2,4,5] : List Nat)[i] ([0,1,2,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark1 : ∀ i j : Fin 5, case31_p1_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,4,5] [(0,2),(0,4)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 5).all (fun i => (List.finRange 5).all (fun j => !(case31_p1_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,4,5] [(0,2),(0,4)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted1 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case31_p1_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan1 labels1 prefix1 ρ ((case31_p1_win k hk).root _ _ ρ π adj1 mark1 h)

def plan2 : Plan := (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)])
private theorem prefix2 : (drawingData (build spec)).checkPrefix plan2 = true := by decide +kernel
private theorem labels2 : coversLabels (build spec) plan2 = true := by decide +kernel
private theorem adj2 : ∀ i j : Fin 6, ((drawingData (build spec)).patch (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)])).inner i j → case31_p2_adj i j = true := by
  change ∀ i j : Fin 6, (drawingData (build spec)).edge ([0,1,2,3,4,5] : List Nat)[i] ([0,1,2,3,4,5] : List Nat)[j] = true → _
  decide +kernel
private theorem mark2 : ∀ i j : Fin 6, case31_p2_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 6).all (fun i => (List.finRange 6).all (fun j => !(case31_p2_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3,4,5] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted2 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case31_p2_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3,4,5] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan2 labels2 prefix2 ρ ((case31_p2_win k hk).root _ _ ρ π adj2 mark2 h)

private theorem exception0 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,0,18,18,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,0,18,18,31,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad00.outs Layers.Cert.Case31Bad00.finalRoutes Layers.Cert.Case31Bad00.stages Layers.Cert.Case31Bad00.valid
  exact rooted1 ρ k hk τ bound

private theorem exception1 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,0,18,24,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,0,18,24,31,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad01.outs Layers.Cert.Case31Bad01.finalRoutes Layers.Cert.Case31Bad01.stages Layers.Cert.Case31Bad01.valid
  exact rooted2 ρ k hk τ bound

private theorem exception2 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,0,18,26,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,0,18,26,31,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad02.outs Layers.Cert.Case31Bad02.finalRoutes Layers.Cert.Case31Bad02.stages Layers.Cert.Case31Bad02.valid
  exact rooted2 ρ k hk τ bound

private theorem exception3 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,2,2,24,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,2,2,24,31,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad03.outs Layers.Cert.Case31Bad03.finalRoutes Layers.Cert.Case31Bad03.stages Layers.Cert.Case31Bad03.valid
  exact rooted2 ρ k hk τ bound

private theorem exception4 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,2,18,24,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,2,18,24,31,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad04.outs Layers.Cert.Case31Bad04.finalRoutes Layers.Cert.Case31Bad04.stages Layers.Cert.Case31Bad04.valid
  exact rooted2 ρ k hk τ bound

private theorem exception5 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,6,18,18,25,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,6,18,18,25,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad05.outs Layers.Cert.Case31Bad05.finalRoutes Layers.Cert.Case31Bad05.stages Layers.Cert.Case31Bad05.valid
  exact rooted1 ρ k hk τ bound

private theorem exception6 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,6,18,24,25,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,6,18,24,25,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad06.outs Layers.Cert.Case31Bad06.finalRoutes Layers.Cert.Case31Bad06.stages Layers.Cert.Case31Bad06.valid
  exact rooted1 ρ k hk τ bound

private theorem exception7 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,6,18,24,27,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,6,18,24,27,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad07.outs Layers.Cert.Case31Bad07.finalRoutes Layers.Cert.Case31Bad07.stages Layers.Cert.Case31Bad07.valid
  exact rooted2 ρ k hk τ bound

private theorem exception8 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,6,18,25,26,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,6,18,25,26,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad08.outs Layers.Cert.Case31Bad08.finalRoutes Layers.Cert.Case31Bad08.stages Layers.Cert.Case31Bad08.valid
  exact rooted1 ρ k hk τ bound

private theorem exception9 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,8,18,18,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,8,18,18,31,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad09.outs Layers.Cert.Case31Bad09.finalRoutes Layers.Cert.Case31Bad09.stages Layers.Cert.Case31Bad09.valid
  exact rooted1 ρ k hk τ bound

private theorem exception10 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [0,14,18,18,25,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [0,14,18,18,25,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad10.outs Layers.Cert.Case31Bad10.finalRoutes Layers.Cert.Case31Bad10.stages Layers.Cert.Case31Bad10.valid
  exact rooted1 ρ k hk τ bound

private theorem exception11 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [2,2,16,24,31,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [2,2,16,24,31,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad11.outs Layers.Cert.Case31Bad11.finalRoutes Layers.Cert.Case31Bad11.stages Layers.Cert.Case31Bad11.valid
  exact rooted2 ρ k hk τ bound

private theorem exception12 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [2,6,18,24,24,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [2,6,18,24,24,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad12.outs Layers.Cert.Case31Bad12.finalRoutes Layers.Cert.Case31Bad12.stages Layers.Cert.Case31Bad12.valid
  exact rooted1 ρ k hk τ bound

private theorem exception13 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [2,6,18,24,25,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [2,6,18,24,25,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad13.outs Layers.Cert.Case31Bad13.finalRoutes Layers.Cert.Case31Bad13.stages Layers.Cert.Case31Bad13.valid
  exact rooted1 ρ k hk τ bound

private theorem exception14 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [2,6,19,24,24,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [2,6,19,24,24,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad14.outs Layers.Cert.Case31Bad14.finalRoutes Layers.Cert.Case31Bad14.stages Layers.Cert.Case31Bad14.valid
  exact rooted2 ρ k hk τ bound

private theorem exception15 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [2,7,18,24,24,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [2,7,18,24,24,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad15.outs Layers.Cert.Case31Bad15.finalRoutes Layers.Cert.Case31Bad15.stages Layers.Cert.Case31Bad15.valid
  exact rooted2 ρ k hk τ bound

private theorem exception16 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [3,6,18,24,24,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [3,6,18,24,24,31] [0,1,2,3,4,5] ρ π h Layers.Cert.Case31Bad16.outs Layers.Cert.Case31Bad16.finalRoutes Layers.Cert.Case31Bad16.stages Layers.Cert.Case31Bad16.valid
  exact rooted2 ρ k hk τ bound

private theorem exception17 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4,5] [6,8,18,18,25,31] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,2,3,4,5] [6,8,18,18,25,31] [0,1,2,4,5] ρ π h Layers.Cert.Case31Bad17.outs Layers.Cert.Case31Bad17.finalRoutes Layers.Cert.Case31Bad17.stages Layers.Cert.Case31Bad17.valid
  exact rooted1 ρ k hk τ bound

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,2,3,4,5] ρ Layers.Cert.Case31Primary.outs Layers.Cert.Case31Primary.finalRoutes Layers.Cert.Case31Primary.stages Layers.Cert.Case31Primary.valid
  change k ∈ case31_p0_keys ++ [[0,0,18,18,31,31],[0,0,18,24,31,31],[0,0,18,26,31,31],[0,2,2,24,31,31],[0,2,18,24,31,31],[0,6,18,18,25,31],[0,6,18,24,25,31],[0,6,18,24,27,31],[0,6,18,25,26,31],[0,8,18,18,31,31],[0,14,18,18,25,31],[2,2,16,24,31,31],[2,6,18,24,24,31],[2,6,18,24,25,31],[2,6,19,24,24,31],[2,7,18,24,24,31],[3,6,18,24,24,31],[6,8,18,18,25,31]] at hk
  rcases List.mem_append.mp hk with yes | no
  · exact rooted0 ρ k yes π bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    rcases no with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · subst k; exact exception0 ρ π bound
    · subst k; exact exception1 ρ π bound
    · subst k; exact exception2 ρ π bound
    · subst k; exact exception3 ρ π bound
    · subst k; exact exception4 ρ π bound
    · subst k; exact exception5 ρ π bound
    · subst k; exact exception6 ρ π bound
    · subst k; exact exception7 ρ π bound
    · subst k; exact exception8 ρ π bound
    · subst k; exact exception9 ρ π bound
    · subst k; exact exception10 ρ π bound
    · subst k; exact exception11 ρ π bound
    · subst k; exact exception12 ρ π bound
    · subst k; exact exception13 ρ π bound
    · subst k; exact exception14 ρ π bound
    · subst k; exact exception15 ρ π bound
    · subst k; exact exception16 ρ π bound
    · subst k; exact exception17 ρ π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case31
