import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 29, terminal plan 3.
The terminal vertices have original indices [0, 1, 2, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case29_p3_adj (i j : Fin 6) : Bool :=
  (#[62, 5, 11, 21, 41, 17] : Array Nat)[i.val]!.testBit j.val
def case29_p3_mark (i j : Fin 6) : Bool :=
  (#[62, 5, 11, 21, 41, 17] : Array Nat)[i.val]!.testBit j.val
private def case29_p3_moves : List (Action 6) :=
  [.one 0, .one 1, .one 2, .one 3, .one 4, .one 5, .swap 0 1, .swap 0 2, .swap 0 3, .swap 0 4, .swap 0 5, .swap 1 2, .swap 2 3, .swap 3 4, .swap 4 5]

private theorem case29_p3_valid :
    ∀ t ∈ case29_p3_moves, Action.valid case29_p3_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case29_p3_moves.all (Action.valid case29_p3_mark) = true)

private def case29_p3_check (k : List Nat) : Bool :=
  verify (fastInward case29_p3_adj) (fastSlice 6) case29_p3_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case29_p3_block0 : List (List Nat) :=
  [[0, 0, 34, 44, 63, 63],
   [0, 0, 34, 47, 60, 63],
   [0, 0, 44, 47, 50, 63],
   [0, 0, 47, 47, 50, 60],
   [0, 2, 32, 44, 63, 63],
   [0, 2, 32, 47, 60, 63],
   [0, 2, 44, 47, 48, 63],
   [0, 2, 47, 47, 48, 60]]
private theorem case29_p3_block0_ok : case29_p3_block0.all case29_p3_check = true := by decide +kernel

private def case29_p3_block1 : List (List Nat) :=
  [[0, 12, 32, 34, 63, 63],
   [0, 12, 32, 47, 50, 63],
   [0, 12, 34, 47, 48, 63],
   [0, 15, 32, 34, 60, 63],
   [0, 15, 32, 44, 50, 63],
   [0, 15, 32, 47, 50, 60],
   [0, 15, 34, 44, 48, 63],
   [0, 15, 34, 47, 48, 60]]
private theorem case29_p3_block1_ok : case29_p3_block1.all case29_p3_check = true := by decide +kernel

private def case29_p3_block2 : List (List Nat) :=
  [[0, 28, 32, 34, 47, 63],
   [0, 28, 32, 47, 47, 50],
   [0, 28, 34, 47, 47, 48],
   [0, 31, 32, 34, 47, 60],
   [0, 31, 32, 44, 47, 50],
   [0, 31, 34, 44, 47, 48],
   [2, 12, 32, 32, 63, 63],
   [2, 12, 32, 47, 48, 63]]
private theorem case29_p3_block2_ok : case29_p3_block2.all case29_p3_check = true := by decide +kernel

private def case29_p3_block3 : List (List Nat) :=
  [[2, 15, 32, 32, 60, 63],
   [2, 15, 32, 44, 48, 63],
   [2, 15, 32, 47, 48, 60],
   [2, 28, 32, 32, 47, 63],
   [2, 28, 32, 47, 47, 48],
   [2, 31, 32, 32, 47, 60],
   [2, 31, 32, 44, 47, 48],
   [12, 15, 32, 32, 50, 63]]
private theorem case29_p3_block3_ok : case29_p3_block3.all case29_p3_check = true := by decide +kernel

private def case29_p3_block4 : List (List Nat) :=
  [[12, 15, 32, 34, 48, 63],
   [12, 31, 32, 32, 47, 50],
   [12, 31, 32, 34, 47, 48],
   [15, 28, 32, 32, 47, 50],
   [15, 28, 32, 34, 47, 48]]
private theorem case29_p3_block4_ok : case29_p3_block4.all case29_p3_check = true := by decide +kernel

def case29_p3_keys : List (List Nat) :=
  case29_p3_block0 ++
  case29_p3_block1 ++
  case29_p3_block2 ++
  case29_p3_block3 ++
  case29_p3_block4

theorem case29_p3_win (key : List Nat) (h : key ∈ case29_p3_keys) :
    Won case29_p3_adj case29_p3_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case29_p3_keys.all case29_p3_check = true := by
    simp only [case29_p3_keys,List.all_append,
      case29_p3_block0_ok, case29_p3_block1_ok, case29_p3_block2_ok, case29_p3_block3_ok, case29_p3_block4_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case29_p3_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case29_p3_valid _ _ ck

end Recolor.Terminal
