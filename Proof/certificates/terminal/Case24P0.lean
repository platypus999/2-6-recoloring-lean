import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 24, terminal plan 0.
The terminal vertices have original indices [0, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case24_p0_adj (i j : Fin 4) : Bool :=
  (#[14, 5, 11, 5] : Array Nat)[i.val]!.testBit j.val
def case24_p0_mark (i j : Fin 4) : Bool :=
  (#[2, 5, 10, 4] : Array Nat)[i.val]!.testBit j.val
private def case24_p0_moves : List (Action 4) :=
  [.one 0, .one 1, .one 2, .one 3, .swap 0 1, .swap 1 2, .swap 2 3]

private theorem case24_p0_valid :
    ∀ t ∈ case24_p0_moves, Action.valid case24_p0_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case24_p0_moves.all (Action.valid case24_p0_mark) = true)

private def case24_p0_check (k : List Nat) : Bool :=
  verify (fastInward case24_p0_adj) (fastSlice 4) case24_p0_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case24_p0_block0 : List (List Nat) :=
  [[0, 0, 2, 14, 15, 15],
   [0, 0, 3, 14, 14, 15],
   [0, 0, 6, 10, 15, 15],
   [0, 0, 6, 11, 14, 15],
   [0, 0, 7, 10, 14, 15],
   [0, 0, 7, 11, 14, 14],
   [0, 1, 2, 14, 14, 15],
   [0, 1, 6, 10, 14, 15],
   [0, 1, 6, 11, 14, 14],
   [0, 2, 2, 12, 15, 15],
   [0, 2, 2, 13, 14, 15],
   [0, 2, 3, 12, 14, 15],
   [0, 2, 3, 13, 14, 14],
   [0, 2, 4, 10, 15, 15],
   [0, 2, 4, 11, 14, 15],
   [0, 2, 5, 10, 14, 15]]
private theorem case24_p0_block0_ok : case24_p0_block0.all case24_p0_check = true := by decide +kernel

private def case24_p0_block1 : List (List Nat) :=
  [[0, 2, 5, 11, 14, 14],
   [0, 2, 6, 8, 15, 15],
   [0, 2, 6, 9, 14, 15],
   [0, 2, 6, 10, 13, 15],
   [0, 2, 6, 11, 12, 15],
   [0, 2, 6, 11, 13, 14],
   [0, 2, 7, 8, 14, 15],
   [0, 2, 7, 9, 14, 14],
   [0, 2, 7, 10, 12, 15],
   [0, 2, 7, 10, 13, 14],
   [0, 2, 7, 11, 12, 14],
   [0, 3, 4, 10, 14, 15],
   [0, 3, 4, 11, 14, 14],
   [0, 3, 6, 8, 14, 15],
   [0, 3, 6, 9, 14, 14],
   [0, 3, 6, 10, 12, 15]]
private theorem case24_p0_block1_ok : case24_p0_block1.all case24_p0_check = true := by decide +kernel

private def case24_p0_block2 : List (List Nat) :=
  [[0, 3, 6, 10, 13, 14],
   [0, 3, 6, 11, 12, 14],
   [0, 4, 6, 10, 11, 15],
   [0, 4, 6, 11, 11, 14],
   [0, 4, 7, 10, 11, 14],
   [0, 5, 6, 10, 11, 14],
   [0, 6, 6, 8, 11, 15],
   [0, 6, 6, 9, 10, 15],
   [0, 6, 6, 9, 11, 14],
   [0, 6, 6, 10, 11, 13],
   [0, 6, 6, 11, 11, 12],
   [0, 6, 7, 8, 11, 14],
   [0, 6, 7, 9, 10, 14],
   [0, 6, 7, 10, 11, 12],
   [1, 2, 2, 12, 14, 15],
   [1, 2, 2, 13, 14, 14]]
private theorem case24_p0_block2_ok : case24_p0_block2.all case24_p0_check = true := by decide +kernel

private def case24_p0_block3 : List (List Nat) :=
  [[1, 2, 4, 10, 14, 15],
   [1, 2, 4, 11, 14, 14],
   [1, 2, 6, 8, 14, 15],
   [1, 2, 6, 9, 14, 14],
   [1, 2, 6, 10, 12, 15],
   [1, 2, 6, 10, 13, 14],
   [1, 2, 6, 11, 12, 14],
   [1, 4, 6, 10, 11, 14],
   [1, 6, 6, 8, 11, 14],
   [1, 6, 6, 9, 10, 14],
   [1, 6, 6, 10, 11, 12],
   [2, 2, 2, 12, 13, 15],
   [2, 2, 2, 13, 13, 14],
   [2, 2, 3, 12, 12, 15],
   [2, 2, 3, 12, 13, 14],
   [2, 2, 4, 8, 15, 15]]
private theorem case24_p0_block3_ok : case24_p0_block3.all case24_p0_check = true := by decide +kernel

private def case24_p0_block4 : List (List Nat) :=
  [[2, 2, 4, 9, 14, 15],
   [2, 2, 4, 10, 13, 15],
   [2, 2, 4, 11, 12, 15],
   [2, 2, 4, 11, 13, 14],
   [2, 2, 5, 8, 14, 15],
   [2, 2, 5, 9, 14, 14],
   [2, 2, 5, 10, 12, 15],
   [2, 2, 5, 11, 12, 14],
   [2, 2, 6, 8, 13, 15],
   [2, 2, 6, 9, 12, 15],
   [2, 2, 6, 9, 13, 14],
   [2, 2, 6, 10, 13, 13],
   [2, 2, 6, 11, 12, 13],
   [2, 2, 7, 8, 12, 15],
   [2, 2, 7, 8, 13, 14],
   [2, 2, 7, 9, 12, 14]]
private theorem case24_p0_block4_ok : case24_p0_block4.all case24_p0_check = true := by decide +kernel

private def case24_p0_block5 : List (List Nat) :=
  [[2, 2, 7, 10, 12, 13],
   [2, 2, 7, 11, 12, 12],
   [2, 3, 4, 8, 14, 15],
   [2, 3, 4, 9, 14, 14],
   [2, 3, 4, 10, 12, 15],
   [2, 3, 4, 11, 12, 14],
   [2, 3, 6, 8, 12, 15],
   [2, 3, 6, 8, 13, 14],
   [2, 3, 6, 9, 12, 14],
   [2, 3, 6, 10, 12, 13],
   [2, 3, 6, 11, 12, 12],
   [2, 4, 6, 8, 11, 15],
   [2, 4, 6, 9, 10, 15],
   [2, 4, 6, 9, 11, 14],
   [2, 4, 6, 10, 11, 13],
   [2, 4, 6, 11, 11, 12]]
private theorem case24_p0_block5_ok : case24_p0_block5.all case24_p0_check = true := by decide +kernel

private def case24_p0_block6 : List (List Nat) :=
  [[2, 4, 7, 8, 11, 14],
   [2, 4, 7, 9, 10, 14],
   [2, 4, 7, 10, 11, 12],
   [2, 5, 6, 8, 11, 14],
   [2, 5, 6, 9, 10, 14],
   [2, 5, 6, 10, 11, 12],
   [2, 6, 6, 8, 9, 15],
   [2, 6, 6, 8, 11, 13],
   [2, 6, 6, 9, 9, 14],
   [2, 6, 6, 9, 10, 13],
   [2, 6, 6, 9, 11, 12],
   [2, 6, 7, 8, 9, 14],
   [2, 6, 7, 8, 11, 12],
   [2, 6, 7, 9, 10, 12],
   [3, 4, 6, 8, 11, 14],
   [3, 4, 6, 9, 10, 14]]
private theorem case24_p0_block6_ok : case24_p0_block6.all case24_p0_check = true := by decide +kernel

private def case24_p0_block7 : List (List Nat) :=
  [[3, 4, 6, 10, 11, 12],
   [3, 6, 6, 8, 9, 14],
   [3, 6, 6, 8, 11, 12],
   [3, 6, 6, 9, 10, 12]]
private theorem case24_p0_block7_ok : case24_p0_block7.all case24_p0_check = true := by decide +kernel

def case24_p0_keys : List (List Nat) :=
  case24_p0_block0 ++
  case24_p0_block1 ++
  case24_p0_block2 ++
  case24_p0_block3 ++
  case24_p0_block4 ++
  case24_p0_block5 ++
  case24_p0_block6 ++
  case24_p0_block7

theorem case24_p0_win (key : List Nat) (h : key ∈ case24_p0_keys) :
    Won case24_p0_adj case24_p0_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case24_p0_keys.all case24_p0_check = true := by
    simp only [case24_p0_keys,List.all_append,
      case24_p0_block0_ok, case24_p0_block1_ok, case24_p0_block2_ok, case24_p0_block3_ok, case24_p0_block4_ok, case24_p0_block5_ok, case24_p0_block6_ok, case24_p0_block7_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case24_p0_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case24_p0_valid _ _ ck

end Recolor.Terminal
