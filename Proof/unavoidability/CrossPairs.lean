import unavoidability.Contacts

namespace Recolor.Separation
variable {V : Type*} [DecidableEq V]

/-- In a closed sequence of five symbols, a change of symbol occurs either
    zero times or at least twice. -/
theorem five_changes (a : Fin 5 → V) :
    (∀ i, a i = a 0) ∨ ∃ i j : Fin 5, i ≠ j ∧ a i ≠ a (i+1) ∧ a j ≠ a (j+1) := by
  by_cases h0 : a 0 = a 1 <;> by_cases h1 : a 1 = a 2 <;> by_cases h2 : a 2 = a 3 <;> by_cases h3 : a 3 = a 4 <;> by_cases h4 : a 4 = a 0
  all_goals first
    | exact .inr ⟨0,1,by decide,h0,h1⟩
    | exact .inr ⟨0,2,by decide,h0,h2⟩
    | exact .inr ⟨0,3,by decide,h0,h3⟩
    | exact .inr ⟨0,4,by decide,h0,h4⟩
    | exact .inr ⟨1,2,by decide,h1,h2⟩
    | exact .inr ⟨1,3,by decide,h1,h3⟩
    | exact .inr ⟨1,4,by decide,h1,h4⟩
    | exact .inr ⟨2,3,by decide,h2,h3⟩
    | exact .inr ⟨2,4,by decide,h2,h4⟩
    | exact .inr ⟨3,4,by decide,h3,h4⟩
    | left; intro i; fin_cases i <;> grind

/-- Boundary-to-interior incidences around a five-cycle. Every vertex i sees
    the vertices on the inner faces of its two incident cycle edges. If they
    are not all the same, at least seven distinct incidences exist. -/
theorem five_crossings (v a : Fin 5 → V) (inj : Function.Injective v)
    (more : ¬ ∀ i, a i = a 0) (T : Finset (V × V))
    (one : ∀ i, (v i, a i) ∈ T) (two : ∀ i, (v (i+1), a i) ∈ T) : 7 ≤ T.card := by
  classical
  obtain ⟨i,j,ne,di,dj⟩ := (five_changes a).resolve_left more
  let base := Finset.univ.image (fun k : Fin 5 => (v k, a k))
  have emb : Function.Injective (fun k : Fin 5 => (v k, a k)) := fun x y h => inj (congrArg Prod.fst h)
  have size : base.card = 5 := by simp [base, Finset.card_image_of_injective _ emb]
  have outside (x : Fin 5) (h : a x ≠ a (x+1)) : (v (x+1),a x) ∉ base := by
    intro hm
    obtain ⟨k,-,hk⟩ := Finset.mem_image.mp hm
    have eq : k = x+1 := inj (congrArg Prod.fst hk)
    exact h (eq ▸ (congrArg Prod.snd hk).symm)
  have ni := outside i di
  have nj := outside j dj
  have neq : (v (i+1),a i) ≠ (v (j+1),a j) :=
    fun e => ne (add_right_cancel (inj (congrArg Prod.fst e)))
  have sub : insert (v (i+1),a i) (insert (v (j+1),a j) base) ⊆ T := by
    intro pair hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact two i
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact two j
    obtain ⟨k,-,rfl⟩ := Finset.mem_image.mp hm
    exact one k
  have hsize := Finset.card_le_card sub
  simp only [Finset.card_insert_of_notMem (show (v (i+1),a i) ∉ insert (v (j+1),a j) base by simp [neq,ni]),
    Finset.card_insert_of_notMem nj, size] at hsize
  exact hsize

end Recolor.Separation
