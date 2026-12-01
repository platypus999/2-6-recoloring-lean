import reducibility.layers.Case16Primary
import reducibility.layers.Case16Bad00
import reducibility.layers.Case16Bad01
import reducibility.layers.Case16Bad02
import reducibility.layers.Case16Bad03
import certificates.terminal.Case16P0
import certificates.terminal.Case16P1

namespace Recolor.Peel.Joins.Case16
open Recolor.Catalog Recolor.Orbits Recolor.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def spec : Nat × List Nat := (6,[5,6,6,0,5])

def plan0 : Plan := (.step [4] [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3)] (.base [0,1,2,3] [(1,2),(2,3)]))
private theorem prefix0 : (drawingData (build spec)).checkPrefix plan0 = true := by decide +kernel
private theorem labels0 : coversLabels (build spec) plan0 = true := by decide +kernel
private theorem adj0 : ∀ i j : Fin 4, ((drawingData (build spec)).patch (.base [0,1,2,3] [(1,2),(2,3)])).inner i j → case16_p0_adj i j = true := by
  change ∀ i j : Fin 4, (drawingData (build spec)).edge ([0,1,2,3] : List Nat)[i] ([0,1,2,3] : List Nat)[j] = true → _
  decide +kernel
private theorem mark0 : ∀ i j : Fin 4, case16_p0_mark i j = true → (drawingData (build spec)).mark (.base [0,1,2,3] [(1,2),(2,3)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => !(case16_p0_mark i j) || ((drawingData (build spec)).mark (.base [0,1,2,3] [(1,2),(2,3)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted0 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case16_p0_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan0 labels0 prefix0 ρ ((case16_p0_win k hk).root _ _ ρ π adj0 mark0 h)

def plan1 : Plan := (.step [1] [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3)] (.base [0,2,3,4] [(0,2)]))
private theorem prefix1 : (drawingData (build spec)).checkPrefix plan1 = true := by decide +kernel
private theorem labels1 : coversLabels (build spec) plan1 = true := by decide +kernel
private theorem adj1 : ∀ i j : Fin 4, ((drawingData (build spec)).patch (.base [0,2,3,4] [(0,2)])).inner i j → case16_p1_adj i j = true := by
  change ∀ i j : Fin 4, (drawingData (build spec)).edge ([0,2,3,4] : List Nat)[i] ([0,2,3,4] : List Nat)[j] = true → _
  decide +kernel
private theorem mark1 : ∀ i j : Fin 4, case16_p1_mark i j = true → (drawingData (build spec)).mark (.base [0,2,3,4] [(0,2)]) i j = true := by
  intro x y edge
  have tab : (List.finRange 4).all (fun i => (List.finRange 4).all (fun j => !(case16_p1_mark i j) || ((drawingData (build spec)).mark (.base [0,2,3,4] [(0,2)]) i j))) = true := by decide +kernel
  simpa [edge] using List.all_eq_true.mp (List.all_eq_true.mp tab x (mem_finRange x)) y (mem_finRange y)
private theorem rooted1 (ρ : (build spec).R → Color) (k : Orbits.Key) (hk : k ∈ case16_p1_keys) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,2,3,4] k ρ π) : (build spec).patch.Rooted ρ :=
  root_of_prefix (build spec) plan1 labels1 prefix1 ρ ((case16_p1_win k hk).root _ _ ρ π adj1 mark1 h)

private theorem exception0 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] [0,2,8,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,1,2,3] [0,2,8,8,15,15] [0,2,3,4] ρ π h Layers.Cert.Case16Bad00.outs Layers.Cert.Case16Bad00.finalRoutes Layers.Cert.Case16Bad00.stages Layers.Cert.Case16Bad00.valid
  exact rooted1 ρ k hk τ bound

private theorem exception1 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] [0,2,8,12,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,1,2,3] [0,2,8,12,15,15] [0,2,3,4] ρ π h Layers.Cert.Case16Bad01.outs Layers.Cert.Case16Bad01.finalRoutes Layers.Cert.Case16Bad01.stages Layers.Cert.Case16Bad01.valid
  exact rooted1 ρ k hk τ bound

private theorem exception2 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] [0,6,8,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,1,2,3] [0,6,8,8,15,15] [0,2,3,4] ρ π h Layers.Cert.Case16Bad02.outs Layers.Cert.Case16Bad02.finalRoutes Layers.Cert.Case16Bad02.stages Layers.Cert.Case16Bad02.valid
  exact rooted1 ρ k hk τ bound

private theorem exception3 (ρ : (build spec).R → Color) (π : PalettePermutation)
    (h : Layers.Allows (build spec) [0,1,2,3] [2,4,8,8,15,15] ρ π) : (build spec).patch.Rooted ρ := by
  obtain ⟨k, hk, τ, bound⟩ := Layers.exceptional (build spec) [0,1,2,3] [2,4,8,8,15,15] [0,2,3,4] ρ π h Layers.Cert.Case16Bad03.outs Layers.Cert.Case16Bad03.finalRoutes Layers.Cert.Case16Bad03.stages Layers.Cert.Case16Bad03.valid
  exact rooted1 ρ k hk τ bound

theorem rooted (ρ : (build spec).R → Color) : (build spec).patch.Rooted ρ := by
  obtain ⟨k,hk,π,bound⟩ := Layers.primary (build spec) [0,1,2,3] ρ Layers.Cert.Case16Primary.outs Layers.Cert.Case16Primary.finalRoutes Layers.Cert.Case16Primary.stages Layers.Cert.Case16Primary.valid
  change k ∈ case16_p0_keys ++ [[0,2,8,8,15,15],[0,2,8,12,15,15],[0,6,8,8,15,15],[2,4,8,8,15,15]] at hk
  rcases List.mem_append.mp hk with yes | no
  · exact rooted0 ρ k yes π bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    rcases no with eq | eq | eq | eq
    · subst k; exact exception0 ρ π bound
    · subst k; exact exception1 ρ π bound
    · subst k; exact exception2 ρ π bound
    · subst k; exact exception3 ρ π bound
theorem reducible : (build spec).patch.Reducible :=
  (build spec).patch.reducible_of_rooted rooted (allBridges spec (by decide +kernel))

end Recolor.Peel.Joins.Case16
