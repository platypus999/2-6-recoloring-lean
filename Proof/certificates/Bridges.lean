import certificates.Construction
import certificates.ListGame

namespace Recolor.Catalog
open ListGame

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp, by simp⟩


def singleBound (s : Drawing) (r : s.R) (x : Nat) : Nat :=
  let n := s.ringNeighbors x
  6 - (n.length + (if r ∈ n then 1 else 0))

def swapBound (s : Drawing) (r t : s.R) (x : Nat) : Nat :=
  let n := s.ringNeighbors x
  6 - (n.length + (if n.contains r != n.contains t then 1 else 0))

def bridgeCheck (s : Drawing) : Bool :=
  let V := List.range s.inner.length
  let R := List.finRange s.boundary.length
  (R.all fun r => check s.xx V.length V (singleBound s r)) &&
    (R.all fun r => R.all fun t => !s.rr r t || check s.xx V.length V (swapBound s r t))

def forbiddenLists (f : Nat → List Color) : Lists Nat := fun x => prune (List.finRange 6) (f x)

theorem forbiddenLists_good {k : Nat → Nat} {V : List Nat} {f : Nat → List Color}
    (size : ∀ x ∈ V, k x ≤ 6 - (f x).length) : goodLists V k (forbiddenLists f) := by
  intro x hx
  have nd : (List.finRange 6).Nodup := by decide
  refine ⟨prune_nodup nd _, ?_⟩
  have len := prune_length (List.finRange 6) (f x)
  rw [List.length_finRange] at len
  have bound := size x hx
  dsimp [forbiddenLists]
  omega

theorem bridge_of_bans {s : Drawing} {k : Nat → Nat} {ρ σ : s.R → Color}
    (f : Nat → List Color) (size : ∀ x ∈ List.range s.inner.length, k x ≤ 6 - (f x).length)
    (ban₁ : ∀ (x : s.X) r, r ∈ s.ringNeighbors x → ρ r ∈ f x)
    (ban₂ : ∀ (x : s.X) r, r ∈ s.ringNeighbors x → σ r ∈ f x)
    (checkOk : check s.xx s.inner.length (List.range s.inner.length) k = true) :
    ∃ a, s.patch.Phi ρ a ∧ s.patch.Phi σ a := by
  obtain ⟨a,hm,proper⟩ := check_sound checkOk (forbiddenLists f) (forbiddenLists_good size)
  have nd : (List.finRange 6).Nodup := by decide
  have inner : ∀ x y : s.X, s.patch.inner x y → a x.val ≠ a y.val := by
    intro x y h
    exact proper x.val (List.mem_range.mpr x.isLt) y.val (List.mem_range.mpr y.isLt) h.1 h.2
  have allowed (x : s.X) : a x.val ∉ f x.val :=
    ((mem_prune nd _).mp (hm x.val (List.mem_range.mpr x.isLt))).2
  exact ⟨fun x => a x.val, ⟨inner, fun x r e eq => allowed x (by change a x.val = ρ r at eq; rw [eq]; exact ban₁ x r e)⟩,
    ⟨inner, fun x r e eq => allowed x (by change a x.val = σ r at eq; rw [eq]; exact ban₂ x r e)⟩⟩

def singleBans (s : Drawing) (ρ σ : s.R → Color) (r : s.R) (x : Nat) : List Color :=
  let n := s.ringNeighbors x
  n.map ρ ++ (if r ∈ n then [σ r] else [])

def swapBans (s : Drawing) (ρ : s.R → Color) (r t : s.R) (x : Nat) : List Color :=
  let n := s.ringNeighbors x
  n.map ρ ++ (if r ∈ n then (if t ∈ n then [] else [ρ t])
    else (if t ∈ n then [ρ r] else []))

theorem bridge_of_check {s : Drawing} (ok : bridgeCheck s = true) :
    ∀ ρ σ, Move s.patch.ring ρ σ → ∃ a, s.patch.Phi ρ a ∧ s.patch.Phi σ a := by
  simp only [bridgeCheck, Bool.and_eq_true, List.all_eq_true, List.length_range] at ok
  intro ρ σ h
  cases h with
  | one r _ same =>
    apply bridge_of_bans (singleBans s ρ σ r) (k := singleBound s r)
    · intro x _
      by_cases e : r ∈ s.ringNeighbors x <;> simp [singleBans,singleBound,e]
    · intro x y hy
      exact List.mem_append_left _ (List.mem_map_of_mem hy)
    · intro x y hy
      by_cases yr : y = r
      · subst y; simp [singleBans,hy]
      · rw [same y yr]
        exact List.mem_append_left _ (List.mem_map_of_mem hy)
    · exact ok.1 r (mem_finRange _)
  | swap r t edge _ left right same =>
    apply bridge_of_bans (swapBans s ρ r t) (k := swapBound s r t)
    · intro x _
      by_cases hr : r ∈ s.ringNeighbors x <;> by_cases ht : t ∈ s.ringNeighbors x <;>
        simp [swapBans,swapBound,hr,ht]
    · intro x y hy
      exact List.mem_append_left _ (List.mem_map_of_mem hy)
    · intro x y hy
      by_cases yr : y = r
      · subst y; rw [left]
        by_cases ht : t ∈ s.ringNeighbors x
        · exact List.mem_append_left _ (List.mem_map_of_mem ht)
        · simp [swapBans,hy,ht]
      · by_cases yt : y = t
        · subst y; rw [right]
          by_cases hr : r ∈ s.ringNeighbors x
          · exact List.mem_append_left _ (List.mem_map_of_mem hr)
          · simp [swapBans,hy,hr]
        · rw [same y yr yt]
          exact List.mem_append_left _ (List.mem_map_of_mem hy)
    · have hrt := ok.2 r (mem_finRange _) t (mem_finRange _)
      change s.rr r t = true at edge
      simpa [edge] using hrt

end Recolor.Catalog
