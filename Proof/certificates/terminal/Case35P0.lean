import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 35, terminal plan 0.
The terminal vertices have original indices [0, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case35_p0_adj (i j : Fin 3) : Bool :=
  (#[6, 5, 3] : Array Nat)[i.val]!.testBit j.val
def case35_p0_mark (i j : Fin 3) : Bool :=
  (#[0, 4, 2] : Array Nat)[i.val]!.testBit j.val
private def case35_p0_moves : List (Action 3) :=
  [.one 0, .one 1, .one 2, .swap 1 2]

private theorem case35_p0_valid :
    ∀ t ∈ case35_p0_moves, Action.valid case35_p0_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case35_p0_moves.all (Action.valid case35_p0_mark) = true)

private def case35_p0_check (k : List Nat) : Bool :=
  verify (fastInward case35_p0_adj) (fastSlice 3) case35_p0_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case35_p0_block0 : List (List Nat) :=
  [[0, 0, 1, 6, 7, 7],
   [0, 0, 2, 5, 7, 7],
   [0, 0, 3, 4, 7, 7],
   [0, 0, 3, 5, 6, 7],
   [0, 1, 2, 5, 6, 7],
   [0, 1, 3, 4, 6, 7],
   [0, 1, 3, 5, 6, 6],
   [0, 2, 3, 4, 5, 7],
   [0, 2, 3, 5, 5, 6],
   [0, 3, 3, 4, 5, 6],
   [1, 2, 3, 4, 5, 6]]
private theorem case35_p0_block0_ok : case35_p0_block0.all case35_p0_check = true := by decide +kernel

def case35_p0_keys : List (List Nat) :=
  case35_p0_block0

theorem case35_p0_win (key : List Nat) (h : key ∈ case35_p0_keys) :
    Won case35_p0_adj case35_p0_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case35_p0_keys.all case35_p0_check = true := by
    simp only [case35_p0_keys,List.all_append,
      case35_p0_block0_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case35_p0_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case35_p0_valid _ _ ck

end Recolor.Terminal
