import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 26, terminal plan 0.
The terminal vertices have original indices [0, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case26_p0_adj (i j : Fin 4) : Bool :=
  (#[14, 5, 11, 5] : Array Nat)[i.val]!.testBit j.val
def case26_p0_mark (i j : Fin 4) : Bool :=
  (#[0, 4, 10, 4] : Array Nat)[i.val]!.testBit j.val
private def case26_p0_moves : List (Action 4) :=
  [.one 0, .one 1, .one 2, .one 3, .swap 1 2, .swap 2 3]

private theorem case26_p0_valid :
    ∀ t ∈ case26_p0_moves, Action.valid case26_p0_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case26_p0_moves.all (Action.valid case26_p0_mark) = true)

private def case26_p0_check (k : List Nat) : Bool :=
  verify (fastInward case26_p0_adj) (fastSlice 4) case26_p0_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case26_p0_block0 : List (List Nat) :=
  [[0, 0, 4, 14, 15, 15],
   [0, 0, 6, 13, 14, 15],
   [0, 0, 7, 12, 14, 15],
   [0, 0, 7, 13, 14, 14],
   [0, 2, 4, 12, 15, 15],
   [0, 2, 4, 13, 14, 15],
   [0, 2, 6, 12, 13, 15],
   [0, 2, 7, 12, 12, 15],
   [0, 2, 7, 12, 13, 14],
   [0, 3, 4, 12, 14, 15],
   [0, 3, 4, 13, 14, 14],
   [0, 3, 6, 12, 12, 15],
   [0, 3, 6, 12, 13, 14],
   [0, 4, 4, 10, 15, 15],
   [0, 4, 4, 11, 14, 15],
   [0, 4, 6, 8, 15, 15]]
private theorem case26_p0_block0_ok : case26_p0_block0.all case26_p0_check = true := by decide +kernel

private def case26_p0_block1 : List (List Nat) :=
  [[0, 4, 6, 9, 14, 15],
   [0, 4, 6, 10, 13, 15],
   [0, 4, 6, 11, 12, 15],
   [0, 4, 6, 11, 13, 14],
   [0, 4, 7, 8, 14, 15],
   [0, 4, 7, 9, 14, 14],
   [0, 4, 7, 10, 12, 15],
   [0, 4, 7, 11, 12, 14],
   [0, 6, 6, 8, 13, 15],
   [0, 6, 6, 9, 12, 15],
   [0, 6, 6, 11, 12, 13],
   [0, 6, 7, 8, 12, 15],
   [0, 6, 7, 8, 13, 14],
   [0, 6, 7, 9, 12, 14],
   [0, 6, 7, 10, 12, 13],
   [0, 6, 7, 11, 12, 12]]
private theorem case26_p0_block1_ok : case26_p0_block1.all case26_p0_check = true := by decide +kernel

private def case26_p0_block2 : List (List Nat) :=
  [[2, 3, 4, 12, 12, 15],
   [2, 3, 4, 12, 13, 14],
   [2, 3, 6, 12, 12, 13],
   [2, 4, 4, 8, 15, 15],
   [2, 4, 4, 9, 14, 15],
   [2, 4, 4, 11, 12, 15],
   [2, 4, 6, 8, 13, 15],
   [2, 4, 6, 9, 12, 15],
   [2, 4, 6, 11, 12, 13],
   [2, 4, 7, 8, 12, 15],
   [2, 4, 7, 9, 12, 14],
   [2, 6, 7, 8, 12, 13],
   [2, 6, 7, 9, 12, 12],
   [3, 4, 4, 8, 14, 15],
   [3, 4, 4, 9, 14, 14],
   [3, 4, 4, 10, 12, 15]]
private theorem case26_p0_block2_ok : case26_p0_block2.all case26_p0_check = true := by decide +kernel

private def case26_p0_block3 : List (List Nat) :=
  [[3, 4, 4, 11, 12, 14],
   [3, 4, 6, 8, 12, 15],
   [3, 4, 6, 8, 13, 14],
   [3, 4, 6, 9, 12, 14],
   [3, 4, 6, 10, 12, 13],
   [3, 4, 6, 11, 12, 12],
   [3, 6, 6, 8, 12, 13],
   [3, 6, 6, 9, 12, 12],
   [4, 4, 6, 8, 11, 15],
   [4, 4, 6, 9, 10, 15],
   [4, 4, 6, 9, 11, 14],
   [4, 4, 6, 11, 11, 12],
   [4, 6, 6, 8, 9, 15],
   [4, 6, 6, 9, 11, 12],
   [4, 6, 7, 8, 9, 14],
   [4, 6, 7, 8, 11, 12]]
private theorem case26_p0_block3_ok : case26_p0_block3.all case26_p0_check = true := by decide +kernel

private def case26_p0_block4 : List (List Nat) :=
  [[4, 6, 7, 9, 10, 12],
   [6, 6, 7, 8, 9, 12]]
private theorem case26_p0_block4_ok : case26_p0_block4.all case26_p0_check = true := by decide +kernel

def case26_p0_keys : List (List Nat) :=
  case26_p0_block0 ++
  case26_p0_block1 ++
  case26_p0_block2 ++
  case26_p0_block3 ++
  case26_p0_block4

theorem case26_p0_win (key : List Nat) (h : key ∈ case26_p0_keys) :
    Won case26_p0_adj case26_p0_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case26_p0_keys.all case26_p0_check = true := by
    simp only [case26_p0_keys,List.all_append,
      case26_p0_block0_ok, case26_p0_block1_ok, case26_p0_block2_ok, case26_p0_block3_ok, case26_p0_block4_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case26_p0_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case26_p0_valid _ _ ck

end Recolor.Terminal
