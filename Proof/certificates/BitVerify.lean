import certificates.BitSearch

namespace Recolor.BitKernel
variable {n : Nat}

inductive Action (n : Nat) where
  | one (x : Fin n)
  | swap (x y : Fin n)
  deriving Repr, DecidableEq

def Action.valid (mark : Graph n) : Action n → Bool
  | .one _ => true
  | .swap x y => x != y && mark x y

def Action.apply (clean : Fin n → Nat) (slices : Fin n → Color → Nat) (s : Nat) : Action n → Nat
  | .one x => oneStep clean slices s x
  | .swap x y => swapStep clean slices s x y

def sweep (clean : Fin n → Nat) (slices : Fin n → Color → Nat) (moves : List (Action n)) (s : Nat) :=
  moves.foldl (Action.apply clean slices) s

theorem sweep_sound {adj mark : Graph n} {F : Forbidden n} {root : State n} {s : Nat}
    (moves : List (Action n)) (base : covered (Back adj mark F) root s)
    (valid : ∀ t ∈ moves, Action.valid mark t = true) :
    covered (Back adj mark F) root (sweep (cleanMask (inward adj) (slice n) F) (slice n) moves s) := by
  induction moves generalizing s with
  | nil => exact base
  | cons t ts ih =>
    apply ih _ (fun w hw => valid w (List.mem_cons_of_mem _ hw))
    have hv := valid t List.mem_cons_self
    cases t with
    | one x => exact one_sound base x
    | swap x y =>
      simp [Action.valid] at hv
      exact swap_sound base hv.1 hv.2

def run (full : Nat) (step : Nat → Nat) : Nat → Nat → Bool
  | 0, W => W == full
  | k+1, W => W == full || run full step k (step W)

theorem run_induct {full : Nat} (step : Nat → Nat) (I : Nat → Prop) (preserve : ∀ W, I W → I (step W))
    (k W : Nat) (init : I W) (success : run full step k W = true) : I full := by
  induction k generalizing W with
  | zero => have e : W = full := by simpa [run] using success
            exact e ▸ init
  | succ k ih =>
    simp only [run,Bool.or_eq_true,beq_iff_eq] at success
    rcases success with e | h
    · exact e ▸ init
    · exact ih _ (preserve W init) h

def intersect (full : Nat) : List Nat → Nat
  | [] => full
  | h::t => h &&& intersect full t

theorem mem_intersect {full j : Nat} (xs : List Nat) :
    (intersect full xs).testBit j = true ↔ full.testBit j = true ∧ ∀ v ∈ xs, v.testBit j = true := by
  induction xs with
  | nil => simp [intersect]
  | cons x xs ih =>
    simp only [intersect,Nat.testBit_and,Bool.and_eq_true,ih,List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

/-- Select a set bit by binary partitioning. The chosen position is independently
checked before it serves as the root of the search. -/
def pickBit : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, m =>
    let w := 2^k
    let lo := m % (2^w)
    if lo != 0 then pickBit k lo else w + pickBit k (m >>> w)

def verify (inners : Fin n → Nat) (slices : Fin n → Color → Nat) (moves : List (Action n))
    (fuel : Nat) (F : Forbidden n) : Bool :=
  let clean := cleanMask inners slices F
  let full := 2^(6^n)-1
  let good := intersect full ((List.finRange n).map clean)
  let j := pickBit (depth n) good
  good.testBit j && run full (sweep clean slices moves) fuel (2^j)

def Won (adj mark : Graph n) (F : Forbidden n) : Prop :=
  ∃ root, (∀ x, safe adj F root x) ∧ ∀ a, Path (Back adj mark F) root a

theorem verify_sound (adj mark : Graph n) (moves : List (Action n))
    (valid : ∀ t ∈ moves, Action.valid mark t = true) (fuel : Nat) (F : Forbidden n)
    (yes : verify (inward adj) (slice n) moves fuel F = true) : Won adj mark F := by
  let full := 2^(6^n)-1
  let clean := cleanMask (inward adj) (slice n) F
  let good := intersect full ((List.finRange n).map clean)
  let j := pickBit (depth n) good
  change (good.testBit j && run full (sweep clean (slice n) moves) fuel (2^j)) = true at yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨test,complete⟩ := yes
  obtain ⟨under,all⟩ := (mem_intersect _).mp test
  have bound : j < 6^n := by simpa [full,Nat.testBit_two_pow_sub_one] using under
  let root := decode n j
  have idx : encode root = j := encode_decode bound
  have allSafe (x : Fin n) : safe adj F root x := by
    apply clean_sound
    rw [idx]
    exact all (clean x) (List.mem_map_of_mem (memFin x))
  refine ⟨root,allSafe,?_⟩
  have initial : covered (Back adj mark F) root (2^j) := by
    intro i bit
    have eq : j = i := by simpa [Nat.testBit_two_pow] using bit
    exact ⟨root,idx.trans eq,.nil root⟩
  have finish : covered (Back adj mark F) root full :=
    run_induct _ (covered (Back adj mark F) root) (fun _ cv => sweep_sound moves cv valid) _ _ initial complete
  intro a
  obtain ⟨b,ib,p⟩ := finish (encode a) (by simp [full,Nat.testBit_two_pow_sub_one,encode_lt])
  have eq : b = a := by simpa only [decode_encode] using congrArg (decode n) ib
  exact eq ▸ p

theorem Won.root {adj mark : Graph n} {F : Forbidden n} (h : Won adj mark F)
    {R : Type} (P : Patch (Fin n) R) (M : Fin n → Fin n → Prop) (ρ : R → Color)
    (π : PalettePermutation)
    (adjOk : ∀ x y, P.inner x y → adj x y = true)
    (markOk : ∀ x y, mark x y = true → M x y)
    (bound : ∀ x r c, P.cross x r → π.toFun c = ρ r → F x c = true) : Peel.Root P M ρ := by
  obtain ⟨root,good,reach⟩ := h
  let remap : State n → State n := fun a => π.toFun ∘ a
  refine ⟨remap root,⟨?_,?_⟩,?_⟩
  · intro x y e eq; exact (good x).1 y (by simp [adjOk x y e]) (π.injective eq)
  · intro x r e eq
    have used := bound x r (root x) e eq
    exact Bool.false_ne_true ((good x).2 ▸ used)
  · intro z
    have path := (reach (π.invFun ∘ z)).reverse (F := fun a b => Peel.Descend P M ρ (remap a) (remap b)) (by
      intro a b step
      obtain ⟨move,changed⟩ := step
      have step' := (move.symm.mapColors π.toFun π.injective)
      refine ⟨?_,?_,?_⟩
      · cases step' with
        | one x ch same => exact .one x ch same
        | swap x y e ch l r same => exact .swap x y (markOk x y e) ch l r same
      · intro x y e eq
        have mono := π.injective eq
        by_cases hx : a x = b x
        · by_cases hy : a y = b y
          · exact congrArg π.toFun (hx.symm.trans (mono.trans hy))
          · exact False.elim ((changed y hy).1 x (by simp [adjOk x y e]) mono.symm)
        · exact False.elim ((changed x hx).1 y (by simp [adjOk x y e]) mono)
      · intro x r e eq
        by_cases hx : a x = b x
        · exact (congrArg π.toFun hx).symm.trans eq
        · exact False.elim (Bool.false_ne_true ((changed x hx).2 ▸ bound x r (a x) e eq)))
    have mapped := path.map remap (fun e => e)
    simpa [remap,Function.comp_def,π.rightInv] using mapped

end Recolor.BitKernel
