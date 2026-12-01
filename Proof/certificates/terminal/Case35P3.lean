import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 35, terminal plan 3.
The terminal vertices have original indices [0, 1, 2, 3]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case35_p3_adj (i j : Fin 4) : Bool :=
  (#[14, 5, 11, 5] : Array Nat)[i.val]!.testBit j.val
def case35_p3_mark (i j : Fin 4) : Bool :=
  (#[0, 4, 10, 4] : Array Nat)[i.val]!.testBit j.val
private def case35_p3_moves : List (Action 4) :=
  [.one 0, .one 1, .one 2, .one 3, .swap 1 2, .swap 2 3]

private theorem case35_p3_valid :
    ∀ t ∈ case35_p3_moves, Action.valid case35_p3_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case35_p3_moves.all (Action.valid case35_p3_mark) = true)

private def case35_p3_check (k : List Nat) : Bool :=
  verify (fastInward case35_p3_adj) (fastSlice 4) case35_p3_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case35_p3_block0 : List (List Nat) :=
  [[0, 0, 0, 11, 15, 15],
   [0, 0, 1, 10, 15, 15],
   [0, 0, 1, 11, 14, 15],
   [0, 0, 2, 9, 15, 15],
   [0, 0, 2, 11, 13, 15],
   [0, 0, 3, 8, 15, 15],
   [0, 0, 3, 9, 14, 15],
   [0, 0, 3, 10, 13, 15],
   [0, 0, 3, 11, 12, 15],
   [0, 0, 3, 11, 13, 14],
   [0, 0, 6, 9, 11, 15],
   [0, 0, 6, 11, 11, 13],
   [0, 0, 7, 8, 11, 15],
   [0, 0, 7, 9, 10, 15],
   [0, 0, 7, 9, 11, 14],
   [0, 0, 7, 11, 11, 12]]
private theorem case35_p3_block0_ok : case35_p3_block0.all case35_p3_check = true := by decide +kernel

private def case35_p3_block1 : List (List Nat) :=
  [[0, 1, 2, 8, 15, 15],
   [0, 1, 2, 9, 14, 15],
   [0, 1, 2, 11, 12, 15],
   [0, 1, 3, 8, 14, 15],
   [0, 1, 3, 9, 14, 14],
   [0, 1, 3, 10, 12, 15],
   [0, 1, 3, 11, 12, 14],
   [0, 1, 6, 8, 11, 15],
   [0, 1, 6, 9, 10, 15],
   [0, 1, 6, 9, 11, 14],
   [0, 1, 6, 11, 11, 12],
   [0, 2, 3, 8, 13, 15],
   [0, 2, 3, 9, 12, 15],
   [0, 2, 3, 9, 13, 14],
   [0, 2, 6, 9, 9, 15],
   [0, 2, 6, 9, 11, 13]]
private theorem case35_p3_block1_ok : case35_p3_block1.all case35_p3_check = true := by decide +kernel

private def case35_p3_block2 : List (List Nat) :=
  [[0, 2, 7, 8, 9, 15],
   [0, 2, 7, 9, 11, 12],
   [0, 3, 3, 8, 12, 15],
   [0, 3, 3, 9, 12, 14],
   [0, 3, 6, 8, 9, 15],
   [0, 3, 6, 8, 11, 13],
   [0, 3, 6, 9, 9, 14],
   [0, 3, 6, 9, 10, 13],
   [0, 3, 6, 9, 11, 12],
   [0, 3, 7, 8, 9, 14],
   [0, 3, 7, 8, 11, 12],
   [0, 3, 7, 9, 10, 12],
   [1, 2, 3, 8, 12, 15],
   [1, 2, 3, 9, 12, 14],
   [1, 2, 6, 8, 9, 15],
   [1, 2, 6, 9, 11, 12]]
private theorem case35_p3_block2_ok : case35_p3_block2.all case35_p3_check = true := by decide +kernel

private def case35_p3_block3 : List (List Nat) :=
  [[1, 3, 6, 8, 9, 14],
   [1, 3, 6, 8, 11, 12],
   [1, 3, 6, 9, 10, 12],
   [2, 3, 6, 8, 9, 13],
   [2, 3, 6, 9, 9, 12],
   [2, 3, 7, 8, 9, 12],
   [3, 3, 6, 8, 9, 12]]
private theorem case35_p3_block3_ok : case35_p3_block3.all case35_p3_check = true := by decide +kernel

def case35_p3_keys : List (List Nat) :=
  case35_p3_block0 ++
  case35_p3_block1 ++
  case35_p3_block2 ++
  case35_p3_block3

theorem case35_p3_win (key : List Nat) (h : key ∈ case35_p3_keys) :
    Won case35_p3_adj case35_p3_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case35_p3_keys.all case35_p3_check = true := by
    simp only [case35_p3_keys,List.all_append,
      case35_p3_block0_ok, case35_p3_block1_ok, case35_p3_block2_ok, case35_p3_block3_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case35_p3_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case35_p3_valid _ _ ck

end Recolor.Terminal
