import reducibility.Peel
import reducibility.Signatures

/-! Parallel reachability using natural-number bitsets. Bit i represents the
i-th assignment in base six. Bitwise masks and shifts are computed by Lean's
kernel; this file proves their graph-theoretic meaning. -/
namespace Recolor.BitKernel
abbrev State (n : Nat) := Fin n → Color

def encode : {n : Nat} → State n → Nat
  | 0, _ => 0
  | n+1, a => (a 0).val + 6 * encode (fun i : Fin n => a i.succ)

def decode : (n : Nat) → Nat → State n
  | 0, _ => Fin.elim0
  | n+1, j => Fin.cases ⟨j%6, Nat.mod_lt _ (by decide)⟩ (decode n (j/6))

theorem encode_lt {n} (a : State n) : encode a < 6^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have ht := ih (fun i : Fin n => a i.succ)
    have hc := (a 0).isLt
    rw [encode,Nat.pow_succ]; omega

theorem decode_encode {n} (a : State n) : decode n (encode a) = a := by
  induction n with
  | zero => funext x; exact Fin.elim0 x
  | succ n ih =>
    funext x
    refine Fin.cases ?_ (fun i => ?_) x
    · apply Fin.ext
      simp only [decode,encode,Fin.cases_zero]
      have hc := (a 0).isLt; omega
    · have hc := (a 0).isLt
      have eq : (a 0 + 6 * encode (fun i : Fin n => a i.succ) : Nat) / 6 =
          encode (fun i : Fin n => a i.succ) := by omega
      simpa [encode,decode,eq] using congrFun (ih (fun i : Fin n => a i.succ)) i

theorem encode_decode {n j : Nat} (h : j < 6^n) : encode (decode n j) = j := by
  induction n generalizing j with
  | zero => simp at h; simp [encode]; omega
  | succ n ih =>
    have lt : j/6 < 6^n := by rw [Nat.pow_succ] at h; omega
    simp only [encode,decode,Fin.cases_zero,Fin.cases_succ]
    rw [ih lt]; omega

def set (a : State n) (x : Fin n) (c : Color) : State n :=
  fun y => if y=x then c else a y

theorem encode_set {n} (a : State n) (x : Fin n) (c : Color) :
    encode (set a x c) + (a x).val * 6^x.val = encode a + c.val * 6^x.val := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [encode,set, Fin.succ_ne_zero, Nat.add_comm,Nat.add_left_comm]
    · have h := ih (fun j : Fin n => a j.succ) i
      simp only [encode,set, Ne.symm (Fin.succ_ne_zero i),if_false,Fin.succ_inj, Fin.val_succ,
        Nat.pow_succ, ← Nat.mul_assoc]
      unfold set at h; dsimp only at h; omega

/-- A balanced construction keeps the depth logarithmic in the bitset width. -/
def mask (p : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => if p lo then 1 else 0
  | k+1, lo => let w := 2^k; mask p k lo ||| ((mask p k (lo+w)) <<< w)

theorem test_mask (p : Nat → Bool) (k lo j : Nat) :
    (mask p k lo).testBit j = (decide (j < 2^k) && p (lo+j)) := by
  induction k generalizing lo j with
  | zero =>
    cases j with
    | zero => cases h : p lo <;> simp [mask,h,Nat.testBit]
    | succ j =>
      have b : Nat.testBit 1 (j+1) = false := by
        have h := Nat.testBit_two_pow (n:=0) (m:=j+1)
        simpa using h
      cases h : p lo <;> simp [mask,h,b]
  | succ k ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft,ih,Nat.pow_succ]
    by_cases h : j < 2^k
    · have h2 : j < 2^k*2 := by omega
      simp [h,show ¬2^k ≤ j by omega,h2]
    · have hge : 2^k ≤ j := by omega
      have sum : lo+2^k+(j-2^k)=lo+j := by omega
      have iff : j-2^k < 2^k ↔ j < 2^k*2 := by omega
      by_cases within : j < 2^k*2 <;> simp [h,hge,sum,iff,within]

def depth (n : Nat) := 3*n

theorem enough_depth (n : Nat) : 6^n ≤ 2^(depth n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : depth (n+1) = depth n+3 := by simp [depth,Nat.mul_add]
    rw [Nat.pow_succ,e,Nat.pow_add]
    change 6 ^ n * 6 ≤ 2 ^ depth n * 8
    omega

def statesMask {n : Nat} (p : State n → Bool) :=
  mask (fun j => decide (j < 6^n) && p (decode n j)) (depth n) 0

theorem state_mem {n} (p : State n → Bool) (a : State n) :
    (statesMask p).testBit (encode a) = p a := by
  simp [statesMask,test_mask,encode_lt a,Nat.lt_of_lt_of_le (encode_lt a) (enough_depth n),decode_encode]

theorem state_bound {n} (p : State n → Bool) {j : Nat} (hj : (statesMask p).testBit j) : j < 6^n := by
  simp only [statesMask,test_mask,Bool.and_eq_true,decide_eq_true_eq,Nat.zero_add] at hj
  exact hj.2.1

def unionBits : List Nat → Nat
  | [] => 0
  | v::vs => v ||| unionBits vs

theorem mem_union {ls : List Nat} {j : Nat} :
    (unionBits ls).testBit j = true ↔ ∃ v ∈ ls, v.testBit j = true := by
  induction ls with
  | nil => simp [unionBits]
  | cons x xs ih => simp [unionBits,ih]

def slice (n : Nat) (x : Fin n) (c : Color) :=
  statesMask (fun a => a x == c)

def inward {n} (adj : Fin n → Fin n → Bool) (x : Fin n) :=
  statesMask fun a => (List.finRange n).all fun y => !(adj x y || adj y x) || a x != a y

def cleanMask {n} (inners : Fin n → Nat) (slices : Fin n → Color → Nat)
    (F : Fin n → Color → Bool) (x : Fin n) :=
  inners x &&& unionBits ((List.finRange 6).map (fun c => if F x c then 0 else slices x c))

def memFin {n} (x : Fin n) : x ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨x.val,by simp,by simp⟩

def safe {n} (adj : Fin n → Fin n → Bool) (F : Fin n → Color → Bool) (a : State n) (x : Fin n) : Prop :=
  (∀ y, (adj x y || adj y x) = true → a x ≠ a y) ∧ F x (a x) = false

theorem clean_sound {n} (adj : Fin n → Fin n → Bool) (F : Fin n → Color → Bool)
    (a : State n) (x : Fin n)
    (hm : (cleanMask (inward adj) (slice n) F x).testBit (encode a)) : safe adj F a x := by
  simp only [cleanMask,Nat.testBit_and,Bool.and_eq_true,inward,state_mem,List.all_eq_true] at hm
  obtain ⟨inn,ext⟩ := hm
  refine ⟨fun y he => ?_, ?_⟩
  · have := inn y (memFin y); simpa [he] using this
  · obtain ⟨v,mem,bit⟩ := mem_union.mp ext
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    by_cases h : F x c = true
    · simp [h] at bit
    · have h' : a x = c := by simpa [h,slice,state_mem] using bit
      simp [h',h]

end Recolor.BitKernel
