import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 30, terminal plan 0.
The terminal vertices have original indices [0, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case30_p0_adj (i j : Fin 4) : Bool :=
  (#[14, 5, 11, 5] : Array Nat)[i.val]!.testBit j.val
def case30_p0_mark (i j : Fin 4) : Bool :=
  (#[0, 0, 8, 4] : Array Nat)[i.val]!.testBit j.val
private def case30_p0_moves : List (Action 4) :=
  [.one 0, .one 1, .one 2, .one 3, .swap 2 3]

private theorem case30_p0_valid :
    ∀ t ∈ case30_p0_moves, Action.valid case30_p0_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case30_p0_moves.all (Action.valid case30_p0_mark) = true)

private def case30_p0_check (k : List Nat) : Bool :=
  verify (fastInward case30_p0_adj) (fastSlice 4) case30_p0_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case30_p0_block0 : List (List Nat) :=
  [[0, 0, 0, 14, 15, 15],
   [0, 0, 9, 14, 14, 15],
   [0, 0, 10, 12, 15, 15],
   [0, 0, 10, 13, 14, 15],
   [0, 0, 11, 12, 14, 15],
   [0, 0, 11, 13, 14, 14],
   [0, 1, 8, 14, 14, 15],
   [0, 1, 9, 14, 14, 14],
   [0, 1, 10, 12, 14, 15],
   [0, 1, 10, 13, 14, 14],
   [0, 1, 11, 12, 14, 14],
   [0, 2, 8, 13, 14, 15],
   [0, 2, 9, 12, 14, 15],
   [0, 2, 9, 13, 14, 14],
   [0, 2, 10, 12, 13, 15],
   [0, 2, 10, 13, 13, 14]]
private theorem case30_p0_block0_ok : case30_p0_block0.all case30_p0_check = true := by decide +kernel

private def case30_p0_block1 : List (List Nat) :=
  [[0, 2, 11, 12, 12, 15],
   [0, 2, 11, 12, 13, 14],
   [0, 3, 8, 12, 14, 15],
   [0, 3, 8, 13, 14, 14],
   [0, 3, 9, 12, 14, 14],
   [0, 3, 10, 12, 12, 15],
   [0, 3, 10, 12, 13, 14],
   [0, 3, 11, 12, 12, 14],
   [0, 4, 8, 10, 15, 15],
   [0, 4, 8, 11, 14, 15],
   [0, 4, 9, 10, 14, 15],
   [0, 4, 9, 11, 14, 14],
   [0, 4, 10, 10, 13, 15],
   [0, 4, 10, 11, 12, 15],
   [0, 4, 10, 11, 13, 14],
   [0, 4, 11, 11, 12, 14]]
private theorem case30_p0_block1_ok : case30_p0_block1.all case30_p0_check = true := by decide +kernel

private def case30_p0_block2 : List (List Nat) :=
  [[0, 5, 8, 10, 14, 15],
   [0, 5, 8, 11, 14, 14],
   [0, 5, 9, 10, 14, 14],
   [0, 5, 10, 10, 12, 15],
   [0, 5, 10, 11, 12, 14],
   [0, 6, 8, 9, 14, 15],
   [0, 6, 8, 10, 13, 15],
   [0, 6, 8, 11, 12, 15],
   [0, 6, 8, 11, 13, 14],
   [0, 6, 9, 9, 14, 14],
   [0, 6, 9, 10, 12, 15],
   [0, 6, 9, 10, 13, 14],
   [0, 6, 9, 11, 12, 14],
   [0, 6, 10, 10, 13, 13],
   [0, 6, 10, 11, 12, 13],
   [0, 6, 11, 11, 12, 12]]
private theorem case30_p0_block2_ok : case30_p0_block2.all case30_p0_check = true := by decide +kernel

private def case30_p0_block3 : List (List Nat) :=
  [[0, 7, 8, 8, 14, 15],
   [0, 7, 8, 9, 14, 14],
   [0, 7, 8, 10, 12, 15],
   [0, 7, 8, 10, 13, 14],
   [0, 7, 8, 11, 12, 14],
   [0, 7, 9, 10, 12, 14],
   [0, 7, 10, 10, 12, 13],
   [0, 7, 10, 11, 12, 12],
   [1, 2, 8, 12, 14, 15],
   [1, 2, 8, 13, 14, 14],
   [1, 2, 9, 12, 14, 14],
   [1, 2, 10, 12, 12, 15],
   [1, 2, 10, 12, 13, 14],
   [1, 2, 11, 12, 12, 14],
   [1, 4, 8, 10, 14, 15],
   [1, 4, 8, 11, 14, 14]]
private theorem case30_p0_block3_ok : case30_p0_block3.all case30_p0_check = true := by decide +kernel

private def case30_p0_block4 : List (List Nat) :=
  [[1, 4, 9, 10, 14, 14],
   [1, 4, 10, 10, 12, 15],
   [1, 4, 10, 11, 12, 14],
   [1, 6, 8, 8, 14, 15],
   [1, 6, 8, 9, 14, 14],
   [1, 6, 8, 10, 12, 15],
   [1, 6, 8, 10, 13, 14],
   [1, 6, 8, 11, 12, 14],
   [1, 6, 9, 10, 12, 14],
   [1, 6, 10, 10, 12, 13],
   [1, 6, 10, 11, 12, 12],
   [2, 2, 8, 12, 13, 15],
   [2, 2, 8, 13, 13, 14],
   [2, 2, 9, 12, 12, 15],
   [2, 2, 9, 12, 13, 14],
   [2, 3, 8, 12, 12, 15]]
private theorem case30_p0_block4_ok : case30_p0_block4.all case30_p0_check = true := by decide +kernel

private def case30_p0_block5 : List (List Nat) :=
  [[2, 3, 8, 12, 13, 14],
   [2, 3, 9, 12, 12, 14],
   [2, 4, 8, 9, 14, 15],
   [2, 4, 8, 10, 13, 15],
   [2, 4, 8, 11, 12, 15],
   [2, 4, 8, 11, 13, 14],
   [2, 4, 9, 9, 14, 14],
   [2, 4, 9, 10, 12, 15],
   [2, 4, 9, 10, 13, 14],
   [2, 4, 9, 11, 12, 14],
   [2, 5, 8, 8, 14, 15],
   [2, 5, 8, 9, 14, 14],
   [2, 5, 8, 10, 12, 15],
   [2, 5, 8, 11, 12, 14],
   [2, 5, 9, 10, 12, 14],
   [2, 6, 8, 8, 13, 15]]
private theorem case30_p0_block5_ok : case30_p0_block5.all case30_p0_check = true := by decide +kernel

private def case30_p0_block6 : List (List Nat) :=
  [[2, 6, 8, 9, 12, 15],
   [2, 6, 8, 9, 13, 14],
   [2, 6, 8, 10, 13, 13],
   [2, 6, 8, 11, 12, 13],
   [2, 6, 9, 9, 12, 14],
   [2, 6, 9, 10, 12, 13],
   [2, 6, 9, 11, 12, 12],
   [2, 7, 8, 8, 12, 15],
   [2, 7, 8, 8, 13, 14],
   [2, 7, 8, 9, 12, 14],
   [2, 7, 8, 10, 12, 13],
   [2, 7, 8, 11, 12, 12],
   [2, 7, 9, 10, 12, 12],
   [3, 4, 8, 8, 14, 15],
   [3, 4, 8, 9, 14, 14],
   [3, 4, 8, 10, 12, 15]]
private theorem case30_p0_block6_ok : case30_p0_block6.all case30_p0_check = true := by decide +kernel

private def case30_p0_block7 : List (List Nat) :=
  [[3, 4, 8, 11, 12, 14],
   [3, 4, 9, 10, 12, 14],
   [3, 6, 8, 8, 12, 15],
   [3, 6, 8, 8, 13, 14],
   [3, 6, 8, 9, 12, 14],
   [3, 6, 8, 10, 12, 13],
   [3, 6, 8, 11, 12, 12],
   [3, 6, 9, 10, 12, 12],
   [4, 6, 8, 8, 11, 15],
   [4, 6, 8, 9, 10, 15],
   [4, 6, 8, 9, 11, 14],
   [4, 6, 8, 10, 11, 13],
   [4, 6, 8, 11, 11, 12],
   [4, 6, 9, 9, 10, 14],
   [4, 6, 9, 10, 10, 13],
   [4, 6, 9, 10, 11, 12]]
private theorem case30_p0_block7_ok : case30_p0_block7.all case30_p0_check = true := by decide +kernel

private def case30_p0_block8 : List (List Nat) :=
  [[4, 7, 8, 8, 11, 14],
   [4, 7, 8, 9, 10, 14],
   [4, 7, 8, 10, 11, 12],
   [4, 7, 9, 10, 10, 12],
   [5, 6, 8, 8, 11, 14],
   [5, 6, 8, 9, 10, 14],
   [5, 6, 8, 10, 11, 12],
   [5, 6, 9, 10, 10, 12],
   [6, 6, 8, 8, 9, 15],
   [6, 6, 8, 8, 11, 13],
   [6, 6, 8, 9, 9, 14],
   [6, 6, 8, 9, 10, 13],
   [6, 6, 8, 9, 11, 12],
   [6, 6, 9, 9, 10, 12],
   [6, 7, 8, 8, 9, 14],
   [6, 7, 8, 8, 11, 12]]
private theorem case30_p0_block8_ok : case30_p0_block8.all case30_p0_check = true := by decide +kernel

private def case30_p0_block9 : List (List Nat) :=
  [[6, 7, 8, 9, 10, 12]]
private theorem case30_p0_block9_ok : case30_p0_block9.all case30_p0_check = true := by decide +kernel

def case30_p0_keys : List (List Nat) :=
  case30_p0_block0 ++
  case30_p0_block1 ++
  case30_p0_block2 ++
  case30_p0_block3 ++
  case30_p0_block4 ++
  case30_p0_block5 ++
  case30_p0_block6 ++
  case30_p0_block7 ++
  case30_p0_block8 ++
  case30_p0_block9

theorem case30_p0_win (key : List Nat) (h : key ∈ case30_p0_keys) :
    Won case30_p0_adj case30_p0_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case30_p0_keys.all case30_p0_check = true := by
    simp only [case30_p0_keys,List.all_append,
      case30_p0_block0_ok, case30_p0_block1_ok, case30_p0_block2_ok, case30_p0_block3_ok, case30_p0_block4_ok, case30_p0_block5_ok, case30_p0_block6_ok, case30_p0_block7_ok, case30_p0_block8_ok, case30_p0_block9_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case30_p0_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case30_p0_valid _ _ ck

end Recolor.Terminal
