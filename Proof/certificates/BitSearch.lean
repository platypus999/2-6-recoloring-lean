import certificates.BitKernel

namespace Recolor.BitKernel
variable {n : Nat}
abbrev Graph (n : Nat) := Fin n → Fin n → Bool
abbrev Forbidden (n : Nat) := Fin n → Color → Bool

def Back (adj mark : Graph n) (F : Forbidden n) (a b : State n) : Prop :=
  Move (fun i j => mark i j = true) a b ∧ ∀ x, a x ≠ b x → safe adj F a x

def covered (E : State n → State n → Prop) (root : State n) (W : Nat) : Prop :=
  ∀ j, W.testBit j = true → ∃ a, encode a = j ∧ Path E root a

theorem cover_or {E : State n → State n → Prop} {root : State n} {s t : Nat}
    (hs : covered E root s) (ht : covered E root t) : covered E root (s ||| t) := by
  intro j h
  simp only [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (hs j) (ht j)

theorem cover_union {E : State n → State n → Prop} {root : State n} (ops : List Nat)
    (h : ∀ op ∈ ops, covered E root op) : covered E root (unionBits ops) := by
  intro j yes
  obtain ⟨v,mem,hv⟩ := mem_union.mp yes
  exact h v mem j hv

theorem cover_shift {E : State n → State n → Prop} {root : State n} {W G lo hi : Nat}
    (base : covered E root W) (f : State n → State n)
    (move : ∀ a, G.testBit (encode a) = true →
      encode (f a) + lo = encode a + hi ∧ Path E a (f a)) :
    covered E root (((W &&& G) >>> lo) <<< hi) := by
  intro j use
  simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_and,Bool.and_eq_true] at use
  obtain ⟨lower,old,guard⟩ := use
  have bound : hi ≤ j := of_decide_eq_true lower
  obtain ⟨a,idx,p⟩ := base _ old
  obtain ⟨eq,step⟩ := move a (idx ▸ guard)
  exact ⟨f a,by omega,p.trans step⟩

def weight (x : Fin n) (c : Color) := c.val * 6^x.val

def singleImage (W guard : Nat) (x : Fin n) (c d : Color) :=
  ((W &&& guard) >>> weight x c) <<< weight x d

def oneStep (clean : Fin n → Nat) (slices : Fin n → Color → Nat)
    (W : Nat) (x : Fin n) : Nat :=
  let colors := List.finRange 6
  let projected := unionBits (colors.map fun c => (W &&& (clean x &&& slices x c)) >>> weight x c)
  W ||| unionBits (colors.map fun d => projected <<< weight x d)

theorem one_sound {adj mark : Graph n} {F : Forbidden n} {root : State n} {W : Nat}
    (base : covered (Back adj mark F) root W) (x : Fin n) :
    covered (Back adj mark F) root
      (oneStep (cleanMask (inward adj) (slice n) F) (slice n) W x) := by
  apply cover_or base
  apply cover_union
  intro op mem
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
  intro j yes
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true] at yes
  obtain ⟨lb,hit⟩ := yes
  obtain ⟨t,tMem,hit⟩ := mem_union.mp hit
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp tMem
  have h : (((W &&& (cleanMask (inward adj) (slice n) F x &&& slice n x c)) >>> weight x c)
      <<< weight x d).testBit j = true := by
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true]; exact ⟨lb,hit⟩
  apply cover_shift base (fun a => set a x d) _ j h
  intro a guard
  simp only [Nat.testBit_and,Bool.and_eq_true] at guard
  have ac : a x = c := by simpa [slice,state_mem] using guard.2
  obtain rfl := ac
  refine ⟨encode_set a x d, ?_⟩
  by_cases eq : a x = d
  · have same : set a x d = a := by funext v; by_cases e : v=x <;> simp [set,e,eq]
    change Path _ a (set a x d)
    rw [same]; exact Path.nil _
  · apply Path.single
    refine ⟨.one x (by simpa [set] using eq) (fun z ne => by simp [set,ne]),?_⟩
    intro z changed
    by_cases zx : z = x
    · subst z; exact clean_sound adj F a x guard.1
    · simp [set,zx] at changed

def exchange (a : State n) (x y : Fin n) := set (set a x (a y)) y (a x)

theorem encode_exchange (a : State n) {x y : Fin n} (ne : x ≠ y) :
    encode (exchange a x y) + (weight x (a x) + weight y (a y)) =
    encode a + (weight x (a y) + weight y (a x)) := by
  have first := encode_set a x (a y)
  have last := encode_set (set a x (a y)) y (a x)
  have unchanged : set a x (a y) y = a y := by simp [set,Ne.symm ne]
  rw [unchanged] at last
  dsimp [weight,exchange]; omega

def swapStep (clean : Fin n → Nat) (slices : Fin n → Color → Nat)
    (W : Nat) (x y : Fin n) : Nat :=
  let CC := List.finRange 6
  W ||| unionBits (CC.flatMap (fun c => CC.map (fun d =>
    if c = d then 0 else
      let src := (W &&& ((clean x &&& clean y) &&& (slices x c &&& slices y d))) >>> (weight x c + weight y d)
      src <<< (weight x d + weight y c))))

theorem swap_sound {adj mark : Graph n} {F : Forbidden n} {root : State n} {W : Nat}
    (base : covered (Back adj mark F) root W) {x y : Fin n} (ne : x ≠ y) (edge : mark x y = true) :
    covered (Back adj mark F) root
      (swapStep (cleanMask (inward adj) (slice n) F) (slice n) W x y) := by
  apply cover_or base
  apply cover_union
  intro op mem
  obtain ⟨c,_,cm⟩ := List.mem_flatMap.mp mem
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp cm
  by_cases same : c = d
  · simp only [same,if_pos rfl]; intro j hj; simp at hj
  simp only [if_neg same]
  apply cover_shift base (fun a => exchange a x y)
  intro a guard
  simp only [Nat.testBit_and,Bool.and_eq_true,slice,state_mem,beq_iff_eq] at guard
  obtain ⟨⟨cx,cy⟩,hx,hy⟩ := guard
  subst c; subst d
  refine ⟨encode_exchange a ne, ?_⟩
  apply Path.single
  refine ⟨.swap x y edge same (by simp [exchange,set,ne]) (by simp [exchange,set])
    (fun z zx zy => by simp [exchange,set,zx,zy]), ?_⟩
  intro z changed
  by_cases zx : z = x
  · subst z; exact clean_sound adj F a x cx
  by_cases zy : z = y
  · subst z; exact clean_sound adj F a y cy
  simp [exchange,set,zx,zy] at changed

end Recolor.BitKernel
