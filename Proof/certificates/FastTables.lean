import certificates.FastOps

namespace Recolor.BitKernel

theorem tile_bound (w b count : Nat) (bh : ∀ j, w ≤ j → b.testBit j = false) :
    ∀ j, count*w ≤ j → (tile w b count).testBit j = false := by
  induction count with
  | zero => simp [tile]
  | succ k ih =>
    intro j h
    rw [Nat.succ_mul] at h
    simp [tile,bh j (by omega),Nat.testBit_shiftLeft,ih (j-w) (by omega)]

theorem tile_bit (w b count q j : Nat) (bh : ∀ i, w ≤ i → b.testBit i = false)
    (hq : q < count) (hj : j < w) : (tile w b count).testBit (q*w+j) = b.testBit j := by
  induction count generalizing q with
  | zero => omega
  | succ k ih =>
    cases q with
    | zero =>
      have h : ¬w ≤ j := by omega
      simp [tile,Nat.testBit_shiftLeft,h]
    | succ q =>
      have eq : (q+1)*w+j-w = q*w+j := by rw [Nat.succ_mul]; omega
      have ge : w ≤ (q+1)*w+j := by rw [Nat.succ_mul]; omega
      simp [tile,Nat.testBit_shiftLeft,bh _ ge,ge,eq,ih q (by omega)]

theorem encode_truncate {n : Nat} (a : State (n+1)) :
    encode a = encode (fun i : Fin n => a i.castSucc) + (a (Fin.last n)).val * 6^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => a i.succ)
    rw [encode]
    conv => rhs; lhs; rw [encode]
    change encode (fun i : Fin (n+1) => a i.succ) =
      encode (fun i : Fin n => a i.castSucc.succ) + (a (Fin.last (n+1))).val*6^n at h
    rw [h,Nat.pow_succ,←Nat.mul_assoc]
    have eq : (fun i : Fin n => a i.castSucc.succ) = (fun i => a i.succ.castSucc) := rfl
    rw [eq]; have hz : (a (Fin.castSucc (0 : Fin (n+1)))).val = (a 0).val := rfl
    rw [hz]; omega

theorem fast_last (n : Nat) (c : Color) : fastSlice (n+1) (Fin.last n) c =
    ((2^(6^n))-1) <<< (c.val*6^n) := by simp [fastSlice,stripe]

theorem fast_cast {n : Nat} (y : Fin n) (c : Color) :
    fastSlice (n+1) y.castSucc c = tile (6^n) (fastSlice n y c) 6 := by
  change (if y.val = n then _ else _) = _
  rw [if_neg (Nat.ne_of_lt y.isLt)]; rfl

theorem fast_bound (n : Nat) (x : Fin n) (c : Color) :
    ∀ j, 6^n ≤ j → (fastSlice n x c).testBit j = false := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    refine Fin.lastCases ?_ (fun y => ?_) x
    · intro j hj
      rw [Nat.pow_succ] at hj
      have hc : c.val ≤ 5 := by have := c.isLt; omega
      have hmul : c.val*6^n ≤ 5*6^n := Nat.mul_le_mul_right _ hc
      simp [fast_last,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,show ¬j-c.val*6^n < 6^n by omega]
    · intro j hj
      simp only [fast_cast]
      apply tile_bound _ _ _ (ih y) j
      simpa [Nat.pow_succ,Nat.mul_comm] using hj

theorem fast_mem {n : Nat} (a : State n) (x : Fin n) (c : Color) :
    (fastSlice n x c).testBit (encode a) = (a x == c) := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    let w := 6^n
    let lo := encode fun i : Fin n => a i.castSucc
    let v := (a (Fin.last n)).val
    have low : lo < w := encode_lt _
    have hidx : encode a = v*w+lo := (encode_truncate a).trans (Nat.add_comm ..)
    refine Fin.lastCases ?_ (fun y => ?_) x
    · simp only [fast_last,hidx,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      change (decide (c.val*w ≤ v*w+lo) && decide (v*w+lo-c.val*w < w)) = (a (Fin.last n) == c)
      by_cases eq : v = c.val
      · have ce : a (Fin.last n) = c := Fin.ext eq
        simp [eq,ce,low]
      · have ce : a (Fin.last n) ≠ c := fun h => eq (congrArg Fin.val h)
        by_cases less : v < c.val
        · have m : (v+1)*w ≤ c.val*w := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at m
          simp [ce,show ¬c.val*w ≤ v*w+lo by omega]
        · have m : (c.val+1)*w ≤ v*w := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at m
          simp [ce,show ¬v*w+lo-c.val*w < w by omega]
    · simp only [fast_cast,hidx]
      rw [tile_bit _ _ _ _ _ (fast_bound n y c) (a (Fin.last n)).isLt low]
      exact ih (fun i => a i.castSucc) y

theorem fastSlice_eq (n : Nat) : fastSlice n = slice n := by
  funext x c
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j < 6^n
  · have e := encode_decode h
    have left := fast_mem (decode n j) x c
    have right := state_mem (fun a : State n => a x == c) (decode n j)
    simp only [e] at left right; exact left.trans right.symm
  · have left := fast_bound n x c j (by omega)
    have right : (slice n x c).testBit j = false := by
      cases eq : (slice n x c).testBit j
      · rfl
      · exact False.elim (h (state_bound _ eq))
    exact left.trans right.symm

theorem fastInward_eq {n} (adj : Graph n) : fastInward adj = inward adj := by
  funext x
  apply Nat.eq_of_testBit_eq
  intro j
  have forbidden {x y : Fin n} {i : Nat} :
      (badPair n x y).testBit i = true ↔
        ∃ c : Color, (fastSlice n x c).testBit i = true ∧ (fastSlice n y c).testBit i = true := by
    simp only [badPair,mem_union,List.mem_map,Nat.testBit_and,Bool.and_eq_true]
    constructor
    · rintro ⟨v,⟨c,_,rfl⟩,h⟩; exact ⟨c,by simpa using h⟩
    · rintro ⟨c,h1,h2⟩; exact ⟨_,⟨c,memFin c,rfl⟩,by simp [h1,h2]⟩
  by_cases h : j < 6^n
  · let a := decode n j
    have e : encode a = j := encode_decode h
    have p {y : Fin n} : (badPair n x y).testBit j = true ↔ a x = a y := by
      rw [forbidden,←e]
      simp only [fast_mem,beq_iff_eq]
      constructor
      · rintro ⟨c,hx,hy⟩; exact hx.trans hy.symm
      · intro eq; exact ⟨a x,rfl,eq.symm⟩
    rw [fastInward,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    simp only [h,decide_true,Bool.true_xor]
    rw [←e]; change _ = (statesMask _).testBit (encode a)
    rw [state_mem,e]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro none
      apply List.all_eq_true.mpr
      intro y _
      by_cases edge : (adj x y || adj y x) = true
      · simp only [edge,Bool.not_true,Bool.false_or,bne_iff_ne]
        intro same
        have bit : (unionBits ((List.finRange n).map fun t =>
            if adj x t || adj t x then badPair n x t else 0)).testBit j = true := by
          apply mem_union.mpr
          refine ⟨_,List.mem_map_of_mem (memFin y),?_⟩
          simpa [edge] using (p.mpr same)
        have neg : ¬(unionBits ((List.finRange n).map fun t =>
            if adj x t || adj t x then badPair n x t else 0)).testBit j = true := by
          intro hh; rw [hh] at none; contradiction
        exact neg bit
      · simp [edge]
    · intro all
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨v,vm,hv⟩ := mem_union.mp hit
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp vm
      by_cases edge : (adj x y || adj y x) = true
      · have b := List.all_eq_true.mp all y (memFin y)
        have mono := p.mp (by simpa [edge] using hv)
        simpa [edge,mono] using b
      · simp [edge] at hv
  · have right : (inward adj x).testBit j = false := by
      cases eq : (inward adj x).testBit j
      · rfl
      · exact False.elim (h (state_bound _ eq))
    rw [right,fastInward,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
    simp only [h,decide_false,Bool.false_xor]
    apply Bool.eq_false_iff.mpr
    rintro hit
    obtain ⟨_,⟨y,_,rfl⟩,hy⟩ := (show ∃ t, (∃ y ∈ List.finRange n,
      (if adj x y || adj y x then badPair n x y else 0) = t) ∧ Nat.testBit t j = true by
      simpa only [mem_union,List.mem_map] using hit)
    by_cases edge : (adj x y || adj y x) = true
    · have hp := forbidden.mp (show (badPair n x y).testBit j = true by simpa [edge] using hy)
      obtain ⟨c,hc,_⟩ := hp
      simp [fast_bound n x c j (by omega)] at hc
    · simp [edge] at hy
end Recolor.BitKernel
