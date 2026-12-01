import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 31, terminal plan 2.
The terminal vertices have original indices [0, 1, 2, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case31_p2_adj (i j : Fin 6) : Bool :=
  (#[62, 5, 11, 21, 41, 17] : Array Nat)[i.val]!.testBit j.val
def case31_p2_mark (i j : Fin 6) : Bool :=
  (#[62, 5, 11, 21, 41, 17] : Array Nat)[i.val]!.testBit j.val
private def case31_p2_moves : List (Action 6) :=
  [.one 0, .one 1, .one 2, .one 3, .one 4, .one 5, .swap 0 1, .swap 0 2, .swap 0 3, .swap 0 4, .swap 0 5, .swap 1 2, .swap 2 3, .swap 3 4, .swap 4 5]

private theorem case31_p2_valid :
    ∀ t ∈ case31_p2_moves, Action.valid case31_p2_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case31_p2_moves.all (Action.valid case31_p2_mark) = true)

private def case31_p2_check (k : List Nat) : Bool :=
  verify (fastInward case31_p2_adj) (fastSlice 6) case31_p2_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case31_p2_block0 : List (List Nat) :=
  [[0, 0, 36, 50, 63, 63],
   [0, 0, 36, 54, 63, 63],
   [0, 0, 38, 48, 63, 63],
   [0, 0, 38, 50, 61, 63],
   [0, 0, 38, 52, 63, 63],
   [0, 0, 38, 54, 61, 63],
   [0, 2, 36, 48, 63, 63],
   [0, 2, 36, 52, 63, 63]]
private theorem case31_p2_block0_ok : case31_p2_block0.all case31_p2_check = true := by decide +kernel

private def case31_p2_block1 : List (List Nat) :=
  [[0, 2, 36, 54, 61, 63],
   [0, 2, 38, 48, 61, 63],
   [0, 2, 38, 52, 61, 63],
   [0, 4, 4, 50, 63, 63],
   [0, 4, 6, 48, 63, 63],
   [0, 4, 6, 50, 61, 63],
   [0, 4, 36, 50, 63, 63],
   [0, 4, 38, 48, 63, 63]]
private theorem case31_p2_block1_ok : case31_p2_block1.all case31_p2_check = true := by decide +kernel

private def case31_p2_block2 : List (List Nat) :=
  [[0, 4, 38, 50, 61, 63],
   [0, 6, 6, 48, 61, 63],
   [0, 6, 36, 48, 63, 63],
   [0, 6, 36, 50, 53, 63],
   [0, 6, 36, 50, 55, 61],
   [0, 6, 36, 50, 61, 63],
   [0, 6, 38, 48, 61, 63],
   [0, 12, 36, 50, 55, 63]]
private theorem case31_p2_block2_ok : case31_p2_block2.all case31_p2_check = true := by decide +kernel

private def case31_p2_block3 : List (List Nat) :=
  [[0, 12, 38, 48, 55, 63],
   [0, 12, 38, 50, 53, 63],
   [0, 12, 38, 50, 55, 61],
   [0, 14, 32, 50, 53, 63],
   [0, 14, 32, 50, 55, 61],
   [0, 14, 36, 48, 50, 63],
   [0, 14, 36, 48, 55, 63],
   [0, 14, 36, 49, 50, 63]]
private theorem case31_p2_block3_ok : case31_p2_block3.all case31_p2_check = true := by decide +kernel

private def case31_p2_block4 : List (List Nat) :=
  [[0, 14, 36, 50, 51, 61],
   [0, 14, 36, 50, 53, 59],
   [0, 14, 36, 50, 55, 57],
   [0, 14, 37, 48, 50, 63],
   [0, 14, 38, 48, 53, 63],
   [0, 14, 38, 48, 55, 61],
   [0, 14, 39, 48, 50, 61],
   [2, 4, 4, 48, 63, 63]]
private theorem case31_p2_block4_ok : case31_p2_block4.all case31_p2_check = true := by decide +kernel

private def case31_p2_block5 : List (List Nat) :=
  [[2, 4, 6, 48, 61, 63],
   [2, 4, 36, 48, 63, 63],
   [2, 4, 38, 48, 61, 63],
   [2, 6, 36, 48, 53, 63],
   [2, 6, 36, 48, 55, 61],
   [2, 6, 36, 48, 61, 63],
   [2, 12, 36, 48, 55, 63],
   [2, 12, 38, 48, 53, 63]]
private theorem case31_p2_block5_ok : case31_p2_block5.all case31_p2_check = true := by decide +kernel

private def case31_p2_block6 : List (List Nat) :=
  [[2, 12, 38, 48, 55, 61],
   [2, 14, 32, 48, 53, 63],
   [2, 14, 32, 48, 55, 61],
   [2, 14, 36, 48, 49, 63],
   [2, 14, 36, 48, 51, 61],
   [2, 14, 36, 48, 53, 59],
   [2, 14, 36, 48, 55, 57],
   [3, 14, 36, 48, 50, 61]]
private theorem case31_p2_block6_ok : case31_p2_block6.all case31_p2_check = true := by decide +kernel

private def case31_p2_block7 : List (List Nat) :=
  [[4, 4, 32, 50, 63, 63],
   [4, 4, 34, 48, 63, 63],
   [4, 6, 32, 48, 63, 63],
   [4, 6, 32, 50, 61, 63],
   [4, 6, 34, 48, 61, 63],
   [4, 12, 38, 48, 50, 63],
   [4, 12, 39, 48, 50, 63],
   [4, 14, 32, 48, 50, 63]]
private theorem case31_p2_block7_ok : case31_p2_block7.all case31_p2_check = true := by decide +kernel

private def case31_p2_block8 : List (List Nat) :=
  [[4, 14, 33, 48, 50, 63],
   [4, 14, 35, 48, 50, 61],
   [4, 14, 36, 48, 50, 59],
   [4, 14, 37, 48, 50, 59],
   [4, 14, 38, 48, 48, 63],
   [4, 14, 39, 48, 48, 63],
   [4, 14, 39, 48, 50, 57],
   [4, 15, 36, 48, 50, 63]]
private theorem case31_p2_block8_ok : case31_p2_block8.all case31_p2_check = true := by decide +kernel

private def case31_p2_block9 : List (List Nat) :=
  [[4, 15, 38, 48, 48, 63],
   [4, 15, 38, 48, 50, 61],
   [6, 6, 32, 48, 61, 63],
   [6, 7, 36, 48, 50, 61],
   [6, 12, 36, 48, 50, 63],
   [6, 12, 37, 48, 50, 63],
   [6, 12, 38, 48, 48, 63],
   [6, 12, 39, 48, 48, 63]]
private theorem case31_p2_block9_ok : case31_p2_block9.all case31_p2_check = true := by decide +kernel

private def case31_p2_block10 : List (List Nat) :=
  [[6, 12, 39, 48, 50, 61],
   [6, 14, 37, 48, 48, 63],
   [6, 14, 39, 48, 48, 61],
   [6, 15, 36, 48, 48, 63],
   [6, 15, 36, 48, 50, 61],
   [6, 15, 38, 48, 48, 61],
   [7, 12, 36, 48, 50, 63],
   [7, 12, 38, 48, 48, 63]]
private theorem case31_p2_block10_ok : case31_p2_block10.all case31_p2_check = true := by decide +kernel

private def case31_p2_block11 : List (List Nat) :=
  [[7, 12, 38, 48, 50, 61],
   [7, 14, 32, 48, 50, 61],
   [7, 14, 36, 48, 48, 63],
   [7, 14, 36, 48, 50, 57],
   [7, 14, 38, 48, 48, 61]]
private theorem case31_p2_block11_ok : case31_p2_block11.all case31_p2_check = true := by decide +kernel

def case31_p2_keys : List (List Nat) :=
  case31_p2_block0 ++
  case31_p2_block1 ++
  case31_p2_block2 ++
  case31_p2_block3 ++
  case31_p2_block4 ++
  case31_p2_block5 ++
  case31_p2_block6 ++
  case31_p2_block7 ++
  case31_p2_block8 ++
  case31_p2_block9 ++
  case31_p2_block10 ++
  case31_p2_block11

theorem case31_p2_win (key : List Nat) (h : key ∈ case31_p2_keys) :
    Won case31_p2_adj case31_p2_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case31_p2_keys.all case31_p2_check = true := by
    simp only [case31_p2_keys,List.all_append,
      case31_p2_block0_ok, case31_p2_block1_ok, case31_p2_block2_ok, case31_p2_block3_ok, case31_p2_block4_ok, case31_p2_block5_ok, case31_p2_block6_ok, case31_p2_block7_ok, case31_p2_block8_ok, case31_p2_block9_ok, case31_p2_block10_ok, case31_p2_block11_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case31_p2_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case31_p2_valid _ _ ck

end Recolor.Terminal
