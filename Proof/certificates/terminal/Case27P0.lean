import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 27, terminal plan 0.
The terminal vertices have original indices [0, 1, 2]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case27_p0_adj (i j : Fin 3) : Bool :=
  (#[6, 5, 3] : Array Nat)[i.val]!.testBit j.val
def case27_p0_mark (i j : Fin 3) : Bool :=
  (#[0, 0, 0] : Array Nat)[i.val]!.testBit j.val
private def case27_p0_moves : List (Action 3) :=
  [.one 0, .one 1, .one 2]

private theorem case27_p0_valid :
    ∀ t ∈ case27_p0_moves, Action.valid case27_p0_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case27_p0_moves.all (Action.valid case27_p0_mark) = true)

private def case27_p0_check (k : List Nat) : Bool :=
  verify (fastInward case27_p0_adj) (fastSlice 3) case27_p0_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case27_p0_block0 : List (List Nat) :=
  [[0, 0, 1, 6, 7, 7],
   [0, 0, 2, 5, 7, 7],
   [0, 0, 3, 4, 7, 7],
   [0, 0, 3, 5, 6, 7],
   [0, 1, 1, 6, 6, 7],
   [0, 1, 2, 4, 7, 7],
   [0, 1, 2, 5, 6, 7],
   [0, 1, 3, 4, 6, 7],
   [0, 1, 3, 5, 6, 6],
   [0, 2, 3, 4, 5, 7],
   [0, 2, 3, 5, 5, 6],
   [0, 3, 3, 4, 4, 7],
   [0, 3, 3, 4, 5, 6],
   [1, 1, 2, 4, 6, 7],
   [1, 1, 3, 4, 6, 6],
   [1, 2, 3, 4, 4, 7]]
private theorem case27_p0_block0_ok : case27_p0_block0.all case27_p0_check = true := by decide +kernel

private def case27_p0_block1 : List (List Nat) :=
  [[1, 2, 3, 4, 5, 6],
   [1, 3, 3, 4, 4, 6]]
private theorem case27_p0_block1_ok : case27_p0_block1.all case27_p0_check = true := by decide +kernel

def case27_p0_keys : List (List Nat) :=
  case27_p0_block0 ++
  case27_p0_block1

theorem case27_p0_win (key : List Nat) (h : key ∈ case27_p0_keys) :
    Won case27_p0_adj case27_p0_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case27_p0_keys.all case27_p0_check = true := by
    simp only [case27_p0_keys,List.all_append,
      case27_p0_block0_ok, case27_p0_block1_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case27_p0_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case27_p0_valid _ _ ck

end Recolor.Terminal
