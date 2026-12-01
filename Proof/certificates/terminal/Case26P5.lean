import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 26, terminal plan 5.
The terminal vertices have original indices [0, 1, 2, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case26_p5_adj (i j : Fin 6) : Bool :=
  (#[62, 5, 3, 17, 41, 17] : Array Nat)[i.val]!.testBit j.val
def case26_p5_mark (i j : Fin 6) : Bool :=
  (#[62, 5, 3, 17, 41, 17] : Array Nat)[i.val]!.testBit j.val
private def case26_p5_moves : List (Action 6) :=
  [.one 0, .one 1, .one 2, .one 3, .one 4, .one 5, .swap 0 1, .swap 0 2, .swap 0 3, .swap 0 4, .swap 0 5, .swap 1 2, .swap 3 4, .swap 4 5]

private theorem case26_p5_valid :
    ∀ t ∈ case26_p5_moves, Action.valid case26_p5_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case26_p5_moves.all (Action.valid case26_p5_mark) = true)

private def case26_p5_check (k : List Nat) : Bool :=
  verify (fastInward case26_p5_adj) (fastSlice 6) case26_p5_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case26_p5_block0 : List (List Nat) :=
  [[0, 0, 24, 54, 63, 63],
   [0, 0, 26, 52, 62, 63],
   [0, 0, 26, 54, 61, 63],
   [0, 0, 28, 50, 62, 63],
   [0, 0, 28, 54, 59, 63],
   [0, 0, 30, 48, 63, 63],
   [0, 0, 30, 50, 61, 63],
   [0, 0, 30, 52, 59, 63]]
private theorem case26_p5_block0_ok : case26_p5_block0.all case26_p5_check = true := by decide +kernel

private def case26_p5_block1 : List (List Nat) :=
  [[0, 0, 30, 54, 56, 63],
   [0, 0, 30, 54, 59, 61],
   [0, 2, 24, 52, 62, 63],
   [0, 2, 24, 54, 61, 63],
   [0, 2, 28, 48, 62, 63],
   [0, 2, 28, 54, 56, 63],
   [0, 2, 28, 54, 59, 61],
   [0, 2, 30, 48, 61, 63]]
private theorem case26_p5_block1_ok : case26_p5_block1.all case26_p5_check = true := by decide +kernel

private def case26_p5_block2 : List (List Nat) :=
  [[0, 2, 30, 52, 56, 63],
   [0, 2, 30, 52, 59, 61],
   [0, 4, 24, 50, 62, 63],
   [0, 4, 24, 54, 59, 63],
   [0, 4, 26, 48, 62, 63],
   [0, 4, 26, 54, 56, 63],
   [0, 4, 26, 54, 59, 61],
   [0, 4, 30, 48, 59, 63]]
private theorem case26_p5_block2_ok : case26_p5_block2.all case26_p5_check = true := by decide +kernel

private def case26_p5_block3 : List (List Nat) :=
  [[0, 4, 30, 50, 56, 63],
   [0, 4, 30, 50, 59, 61],
   [0, 6, 24, 48, 63, 63],
   [0, 6, 24, 50, 61, 63],
   [0, 6, 24, 52, 59, 63],
   [0, 6, 24, 54, 56, 63],
   [0, 6, 24, 54, 59, 61],
   [0, 6, 26, 48, 61, 63]]
private theorem case26_p5_block3_ok : case26_p5_block3.all case26_p5_check = true := by decide +kernel

private def case26_p5_block4 : List (List Nat) :=
  [[0, 6, 26, 52, 56, 63],
   [0, 6, 26, 52, 59, 61],
   [0, 6, 28, 48, 59, 63],
   [0, 6, 28, 50, 56, 63],
   [0, 6, 28, 50, 59, 61],
   [0, 6, 30, 48, 56, 63],
   [0, 6, 30, 48, 59, 61],
   [2, 4, 24, 48, 62, 63]]
private theorem case26_p5_block4_ok : case26_p5_block4.all case26_p5_check = true := by decide +kernel

private def case26_p5_block5 : List (List Nat) :=
  [[2, 4, 24, 54, 56, 63],
   [2, 4, 24, 54, 59, 61],
   [2, 4, 30, 48, 56, 63],
   [2, 4, 30, 48, 59, 61],
   [2, 6, 24, 48, 61, 63],
   [2, 6, 24, 52, 56, 63],
   [2, 6, 24, 52, 59, 61],
   [2, 6, 28, 48, 56, 63]]
private theorem case26_p5_block5_ok : case26_p5_block5.all case26_p5_check = true := by decide +kernel

private def case26_p5_block6 : List (List Nat) :=
  [[2, 6, 28, 48, 59, 61],
   [4, 6, 24, 48, 59, 63],
   [4, 6, 24, 50, 56, 63],
   [4, 6, 24, 50, 59, 61],
   [4, 6, 26, 48, 56, 63],
   [4, 6, 26, 48, 59, 61],
   [6, 6, 24, 48, 56, 63],
   [6, 6, 24, 48, 59, 61]]
private theorem case26_p5_block6_ok : case26_p5_block6.all case26_p5_check = true := by decide +kernel

def case26_p5_keys : List (List Nat) :=
  case26_p5_block0 ++
  case26_p5_block1 ++
  case26_p5_block2 ++
  case26_p5_block3 ++
  case26_p5_block4 ++
  case26_p5_block5 ++
  case26_p5_block6

theorem case26_p5_win (key : List Nat) (h : key ∈ case26_p5_keys) :
    Won case26_p5_adj case26_p5_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case26_p5_keys.all case26_p5_check = true := by
    simp only [case26_p5_keys,List.all_append,
      case26_p5_block0_ok, case26_p5_block1_ok, case26_p5_block2_ok, case26_p5_block3_ok, case26_p5_block4_ok, case26_p5_block5_ok, case26_p5_block6_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case26_p5_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case26_p5_valid _ _ ck

end Recolor.Terminal
