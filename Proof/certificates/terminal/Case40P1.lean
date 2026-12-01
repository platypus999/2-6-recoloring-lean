import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 40, terminal plan 1.
The terminal vertices have original indices [0, 1, 2, 3, 4, 5, 6]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case40_p1_adj (i j : Fin 7) : Bool :=
  (#[126, 5, 11, 21, 41, 81, 33] : Array Nat)[i.val]!.testBit j.val
def case40_p1_mark (i j : Fin 7) : Bool :=
  (#[126, 5, 11, 21, 41, 81, 33] : Array Nat)[i.val]!.testBit j.val
private def case40_p1_moves : List (Action 7) :=
  [.one 0, .one 1, .one 2, .one 3, .one 4, .one 5, .one 6, .swap 0 1, .swap 0 2, .swap 0 3, .swap 0 4, .swap 0 5, .swap 0 6, .swap 1 2, .swap 2 3, .swap 3 4, .swap 4 5, .swap 5 6]

private theorem case40_p1_valid :
    ∀ t ∈ case40_p1_moves, Action.valid case40_p1_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case40_p1_moves.all (Action.valid case40_p1_mark) = true)

private def case40_p1_check (k : List Nat) : Bool :=
  verify (fastInward case40_p1_adj) (fastSlice 7) case40_p1_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case40_p1_block0 : List (List Nat) :=
  [[0, 0, 70, 80, 127, 127],
   [0, 0, 70, 95, 112, 127],
   [0, 0, 80, 95, 102, 127]]
private theorem case40_p1_block0_ok : case40_p1_block0.all case40_p1_check = true := by decide +kernel

private def case40_p1_block1 : List (List Nat) :=
  [[0, 0, 95, 95, 102, 112],
   [0, 6, 64, 80, 127, 127],
   [0, 6, 64, 95, 112, 127]]
private theorem case40_p1_block1_ok : case40_p1_block1.all case40_p1_check = true := by decide +kernel

private def case40_p1_block2 : List (List Nat) :=
  [[0, 6, 80, 95, 96, 127],
   [0, 6, 95, 95, 96, 112],
   [0, 16, 64, 70, 127, 127]]
private theorem case40_p1_block2_ok : case40_p1_block2.all case40_p1_check = true := by decide +kernel

private def case40_p1_block3 : List (List Nat) :=
  [[0, 16, 64, 95, 102, 127],
   [0, 16, 70, 95, 96, 127],
   [0, 31, 64, 70, 112, 127]]
private theorem case40_p1_block3_ok : case40_p1_block3.all case40_p1_check = true := by decide +kernel

private def case40_p1_block4 : List (List Nat) :=
  [[0, 31, 64, 80, 102, 127],
   [0, 31, 64, 95, 102, 112],
   [0, 31, 70, 80, 96, 127]]
private theorem case40_p1_block4_ok : case40_p1_block4.all case40_p1_check = true := by decide +kernel

private def case40_p1_block5 : List (List Nat) :=
  [[0, 31, 70, 95, 96, 112],
   [0, 48, 64, 70, 95, 127],
   [0, 48, 64, 95, 95, 102]]
private theorem case40_p1_block5_ok : case40_p1_block5.all case40_p1_check = true := by decide +kernel

private def case40_p1_block6 : List (List Nat) :=
  [[0, 48, 70, 95, 95, 96],
   [0, 63, 64, 70, 95, 112],
   [0, 63, 64, 80, 95, 102]]
private theorem case40_p1_block6_ok : case40_p1_block6.all case40_p1_check = true := by decide +kernel

private def case40_p1_block7 : List (List Nat) :=
  [[0, 63, 70, 80, 95, 96],
   [6, 16, 64, 64, 127, 127],
   [6, 16, 64, 95, 96, 127]]
private theorem case40_p1_block7_ok : case40_p1_block7.all case40_p1_check = true := by decide +kernel

private def case40_p1_block8 : List (List Nat) :=
  [[6, 31, 64, 64, 112, 127],
   [6, 31, 64, 80, 96, 127],
   [6, 31, 64, 95, 96, 112]]
private theorem case40_p1_block8_ok : case40_p1_block8.all case40_p1_check = true := by decide +kernel

private def case40_p1_block9 : List (List Nat) :=
  [[6, 48, 64, 64, 95, 127],
   [6, 48, 64, 95, 95, 96],
   [6, 63, 64, 64, 95, 112]]
private theorem case40_p1_block9_ok : case40_p1_block9.all case40_p1_check = true := by decide +kernel

private def case40_p1_block10 : List (List Nat) :=
  [[6, 63, 64, 80, 95, 96],
   [16, 31, 64, 64, 102, 127],
   [16, 31, 64, 70, 96, 127]]
private theorem case40_p1_block10_ok : case40_p1_block10.all case40_p1_check = true := by decide +kernel

private def case40_p1_block11 : List (List Nat) :=
  [[16, 63, 64, 64, 95, 102],
   [16, 63, 64, 70, 95, 96],
   [31, 48, 64, 64, 95, 102]]
private theorem case40_p1_block11_ok : case40_p1_block11.all case40_p1_check = true := by decide +kernel

private def case40_p1_block12 : List (List Nat) :=
  [[31, 48, 64, 70, 95, 96]]
private theorem case40_p1_block12_ok : case40_p1_block12.all case40_p1_check = true := by decide +kernel

def case40_p1_keys : List (List Nat) :=
  case40_p1_block0 ++
  case40_p1_block1 ++
  case40_p1_block2 ++
  case40_p1_block3 ++
  case40_p1_block4 ++
  case40_p1_block5 ++
  case40_p1_block6 ++
  case40_p1_block7 ++
  case40_p1_block8 ++
  case40_p1_block9 ++
  case40_p1_block10 ++
  case40_p1_block11 ++
  case40_p1_block12

theorem case40_p1_win (key : List Nat) (h : key ∈ case40_p1_keys) :
    Won case40_p1_adj case40_p1_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case40_p1_keys.all case40_p1_check = true := by
    simp only [case40_p1_keys,List.all_append,
      case40_p1_block0_ok, case40_p1_block1_ok, case40_p1_block2_ok, case40_p1_block3_ok, case40_p1_block4_ok, case40_p1_block5_ok, case40_p1_block6_ok, case40_p1_block7_ok, case40_p1_block8_ok, case40_p1_block9_ok, case40_p1_block10_ok, case40_p1_block11_ok, case40_p1_block12_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case40_p1_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case40_p1_valid _ _ ck

end Recolor.Terminal
