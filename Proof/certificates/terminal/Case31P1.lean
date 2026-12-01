import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 31, terminal plan 1.
The terminal vertices have original indices [0, 1, 2, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case31_p1_adj (i j : Fin 5) : Bool :=
  (#[30, 5, 3, 17, 9] : Array Nat)[i.val]!.testBit j.val
def case31_p1_mark (i j : Fin 5) : Bool :=
  (#[12, 0, 1, 1, 0] : Array Nat)[i.val]!.testBit j.val
private def case31_p1_moves : List (Action 5) :=
  [.one 0, .one 1, .one 2, .one 3, .one 4, .swap 0 2, .swap 0 3]

private theorem case31_p1_valid :
    ∀ t ∈ case31_p1_moves, Action.valid case31_p1_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case31_p1_moves.all (Action.valid case31_p1_mark) = true)

private def case31_p1_check (k : List Nat) : Bool :=
  verify (fastInward case31_p1_adj) (fastSlice 5) case31_p1_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case31_p1_block0 : List (List Nat) :=
  [[0, 0, 20, 22, 31, 31],
   [0, 0, 22, 22, 29, 31],
   [0, 2, 20, 20, 31, 31],
   [0, 2, 20, 22, 29, 31],
   [0, 4, 20, 22, 27, 31],
   [0, 4, 20, 26, 27, 31],
   [0, 4, 20, 27, 30, 31],
   [0, 4, 22, 22, 25, 31],
   [0, 4, 22, 22, 27, 29],
   [0, 4, 22, 24, 27, 31],
   [0, 4, 22, 25, 26, 31],
   [0, 4, 22, 25, 30, 31],
   [0, 4, 22, 26, 27, 29],
   [0, 4, 22, 27, 28, 31],
   [0, 4, 22, 27, 29, 30],
   [0, 6, 20, 20, 27, 31]]
private theorem case31_p1_block0_ok : case31_p1_block0.all case31_p1_check = true := by decide +kernel

private def case31_p1_block1 : List (List Nat) :=
  [[0, 6, 20, 22, 25, 31],
   [0, 6, 20, 22, 27, 29],
   [0, 6, 20, 24, 27, 31],
   [0, 6, 20, 25, 26, 31],
   [0, 6, 20, 25, 30, 31],
   [0, 6, 20, 26, 27, 29],
   [0, 6, 20, 27, 28, 31],
   [0, 6, 20, 27, 29, 30],
   [0, 6, 22, 24, 25, 31],
   [0, 6, 22, 24, 27, 29],
   [0, 6, 22, 25, 28, 31],
   [0, 6, 22, 27, 28, 29],
   [0, 8, 20, 22, 31, 31],
   [0, 8, 22, 22, 29, 31],
   [0, 10, 20, 20, 31, 31],
   [0, 10, 20, 22, 29, 31]]
private theorem case31_p1_block1_ok : case31_p1_block1.all case31_p1_check = true := by decide +kernel

private def case31_p1_block2 : List (List Nat) :=
  [[0, 12, 20, 22, 27, 31],
   [0, 12, 22, 22, 25, 31],
   [0, 12, 22, 22, 27, 29],
   [0, 14, 20, 20, 27, 31],
   [0, 14, 20, 22, 25, 31],
   [0, 14, 20, 22, 27, 29],
   [2, 4, 20, 20, 27, 31],
   [2, 4, 20, 22, 25, 31],
   [2, 4, 20, 22, 27, 29],
   [2, 4, 20, 24, 27, 31],
   [2, 4, 20, 25, 30, 31],
   [2, 4, 20, 27, 28, 31],
   [2, 4, 20, 27, 29, 30],
   [2, 4, 22, 24, 25, 31],
   [2, 4, 22, 24, 27, 29],
   [2, 4, 22, 25, 28, 31]]
private theorem case31_p1_block2_ok : case31_p1_block2.all case31_p1_check = true := by decide +kernel

private def case31_p1_block3 : List (List Nat) :=
  [[2, 4, 22, 27, 28, 29],
   [2, 6, 20, 20, 25, 31],
   [2, 6, 20, 20, 27, 29],
   [2, 6, 20, 24, 25, 31],
   [2, 6, 20, 24, 27, 29],
   [2, 6, 20, 25, 28, 31],
   [2, 6, 20, 27, 28, 29],
   [2, 8, 20, 20, 31, 31],
   [2, 8, 20, 22, 29, 31],
   [2, 12, 20, 20, 27, 31],
   [2, 12, 20, 22, 25, 31],
   [2, 12, 20, 22, 27, 29],
   [2, 14, 20, 20, 25, 31],
   [2, 14, 20, 20, 27, 29],
   [4, 4, 10, 22, 25, 31],
   [4, 4, 20, 26, 27, 31]]
private theorem case31_p1_block3_ok : case31_p1_block3.all case31_p1_check = true := by decide +kernel

private def case31_p1_block4 : List (List Nat) :=
  [[4, 4, 22, 24, 26, 31],
   [4, 4, 22, 24, 27, 31],
   [4, 4, 22, 25, 26, 31],
   [4, 4, 22, 26, 27, 29],
   [4, 6, 8, 22, 25, 31],
   [4, 6, 10, 20, 25, 31],
   [4, 6, 20, 24, 26, 31],
   [4, 6, 20, 24, 27, 31],
   [4, 6, 20, 25, 26, 31],
   [4, 6, 20, 26, 27, 29],
   [4, 6, 22, 24, 24, 31],
   [4, 6, 22, 24, 25, 31],
   [4, 6, 22, 24, 27, 29],
   [4, 8, 15, 22, 22, 25],
   [4, 8, 17, 22, 22, 31],
   [4, 8, 20, 22, 27, 31]]
private theorem case31_p1_block4_ok : case31_p1_block4.all case31_p1_check = true := by decide +kernel

private def case31_p1_block5 : List (List Nat) :=
  [[4, 8, 22, 22, 24, 31],
   [4, 8, 22, 22, 27, 29],
   [4, 10, 15, 20, 22, 25],
   [4, 10, 17, 20, 22, 31],
   [4, 10, 20, 20, 27, 31],
   [4, 10, 20, 22, 24, 31],
   [4, 10, 20, 22, 27, 29],
   [6, 6, 8, 20, 25, 31],
   [6, 6, 20, 24, 24, 31],
   [6, 6, 20, 24, 25, 31],
   [6, 6, 20, 24, 27, 29],
   [6, 8, 15, 20, 22, 25],
   [6, 8, 17, 20, 22, 31],
   [6, 8, 20, 20, 27, 31],
   [6, 8, 20, 22, 24, 31],
   [6, 8, 20, 22, 27, 29]]
private theorem case31_p1_block5_ok : case31_p1_block5.all case31_p1_check = true := by decide +kernel

private def case31_p1_block6 : List (List Nat) :=
  [[6, 10, 15, 20, 20, 25],
   [6, 10, 17, 20, 20, 31],
   [6, 10, 20, 20, 24, 31],
   [6, 10, 20, 20, 27, 29]]
private theorem case31_p1_block6_ok : case31_p1_block6.all case31_p1_check = true := by decide +kernel

def case31_p1_keys : List (List Nat) :=
  case31_p1_block0 ++
  case31_p1_block1 ++
  case31_p1_block2 ++
  case31_p1_block3 ++
  case31_p1_block4 ++
  case31_p1_block5 ++
  case31_p1_block6

theorem case31_p1_win (key : List Nat) (h : key ∈ case31_p1_keys) :
    Won case31_p1_adj case31_p1_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case31_p1_keys.all case31_p1_check = true := by
    simp only [case31_p1_keys,List.all_append,
      case31_p1_block0_ok, case31_p1_block1_ok, case31_p1_block2_ok, case31_p1_block3_ok, case31_p1_block4_ok, case31_p1_block5_ok, case31_p1_block6_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case31_p1_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case31_p1_valid _ _ ck

end Recolor.Terminal
