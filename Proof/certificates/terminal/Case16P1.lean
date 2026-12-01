import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 16, terminal plan 1.
The terminal vertices have original indices [0, 2, 3, 4]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case16_p1_adj (i j : Fin 4) : Bool :=
  (#[14, 5, 3, 1] : Array Nat)[i.val]!.testBit j.val
def case16_p1_mark (i j : Fin 4) : Bool :=
  (#[2, 1, 0, 0] : Array Nat)[i.val]!.testBit j.val
private def case16_p1_moves : List (Action 4) :=
  [.one 0, .one 1, .one 2, .one 3, .swap 0 1]

private theorem case16_p1_valid :
    ∀ t ∈ case16_p1_moves, Action.valid case16_p1_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case16_p1_moves.all (Action.valid case16_p1_mark) = true)

private def case16_p1_check (k : List Nat) : Bool :=
  verify (fastInward case16_p1_adj) (fastSlice 4) case16_p1_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case16_p1_block0 : List (List Nat) :=
  [[0, 0, 12, 12, 15, 15],
   [0, 0, 12, 14, 15, 15],
   [0, 2, 12, 12, 15, 15],
   [0, 4, 8, 12, 15, 15],
   [0, 4, 8, 14, 15, 15],
   [0, 4, 10, 12, 15, 15],
   [0, 6, 8, 12, 15, 15],
   [2, 4, 8, 12, 15, 15],
   [4, 4, 8, 8, 15, 15],
   [4, 4, 8, 10, 15, 15],
   [4, 6, 8, 8, 15, 15]]
private theorem case16_p1_block0_ok : case16_p1_block0.all case16_p1_check = true := by decide +kernel

def case16_p1_keys : List (List Nat) :=
  case16_p1_block0

theorem case16_p1_win (key : List Nat) (h : key ∈ case16_p1_keys) :
    Won case16_p1_adj case16_p1_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case16_p1_keys.all case16_p1_check = true := by
    simp only [case16_p1_keys,List.all_append,
      case16_p1_block0_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case16_p1_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case16_p1_valid _ _ ck

end Recolor.Terminal
