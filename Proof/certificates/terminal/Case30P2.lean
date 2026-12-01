import certificates.FastTables
import reducibility.Orbits

/-! Kernel-checked bitset reachability for case 30, terminal plan 2.
The terminal vertices have original indices [0, 1, 2, 3, 4, 5]. -/
namespace Recolor.Terminal
open BitKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def case30_p2_adj (i j : Fin 6) : Bool :=
  (#[62, 5, 11, 21, 41, 17] : Array Nat)[i.val]!.testBit j.val
def case30_p2_mark (i j : Fin 6) : Bool :=
  (#[62, 5, 11, 21, 41, 17] : Array Nat)[i.val]!.testBit j.val
private def case30_p2_moves : List (Action 6) :=
  [.one 0, .one 1, .one 2, .one 3, .one 4, .one 5, .swap 0 1, .swap 0 2, .swap 0 3, .swap 0 4, .swap 0 5, .swap 1 2, .swap 2 3, .swap 3 4, .swap 4 5]

private theorem case30_p2_valid :
    ∀ t ∈ case30_p2_moves, Action.valid case30_p2_mark t = true :=
  List.all_eq_true.mp (by decide +kernel : case30_p2_moves.all (Action.valid case30_p2_mark) = true)

private def case30_p2_check (k : List Nat) : Bool :=
  verify (fastInward case30_p2_adj) (fastSlice 6) case30_p2_moves 20
    (fun x c => (Orbits.col k c).testBit x.val)

private def case30_p2_block0 : List (List Nat) :=
  [[0, 0, 26, 34, 63, 63],
   [0, 0, 26, 38, 59, 63],
   [0, 0, 30, 34, 59, 63],
   [0, 0, 30, 38, 59, 59],
   [0, 0, 34, 58, 63, 63],
   [0, 0, 34, 59, 62, 63],
   [0, 0, 38, 58, 59, 63],
   [0, 0, 38, 59, 59, 62]]
private theorem case30_p2_block0_ok : case30_p2_block0.all case30_p2_check = true := by decide +kernel

private def case30_p2_block1 : List (List Nat) :=
  [[0, 2, 24, 34, 63, 63],
   [0, 2, 24, 38, 59, 63],
   [0, 2, 26, 32, 63, 63],
   [0, 2, 26, 38, 57, 63],
   [0, 2, 26, 38, 59, 61],
   [0, 2, 28, 34, 59, 63],
   [0, 2, 28, 38, 59, 59],
   [0, 2, 30, 32, 59, 63]]
private theorem case30_p2_block1_ok : case30_p2_block1.all case30_p2_check = true := by decide +kernel

private def case30_p2_block2 : List (List Nat) :=
  [[0, 2, 30, 34, 57, 63],
   [0, 2, 30, 34, 59, 61],
   [0, 2, 30, 38, 57, 59],
   [0, 2, 32, 58, 63, 63],
   [0, 2, 32, 59, 62, 63],
   [0, 2, 34, 56, 63, 63],
   [0, 2, 34, 57, 62, 63],
   [0, 2, 34, 59, 60, 63]]
private theorem case30_p2_block2_ok : case30_p2_block2.all case30_p2_check = true := by decide +kernel

private def case30_p2_block3 : List (List Nat) :=
  [[0, 2, 34, 59, 61, 62],
   [0, 2, 38, 56, 59, 63],
   [0, 2, 38, 57, 58, 63],
   [0, 2, 38, 57, 59, 62],
   [0, 2, 38, 58, 59, 61],
   [0, 2, 38, 59, 59, 60],
   [0, 6, 24, 34, 59, 63],
   [0, 6, 26, 32, 59, 63]]
private theorem case30_p2_block3_ok : case30_p2_block3.all case30_p2_check = true := by decide +kernel

private def case30_p2_block4 : List (List Nat) :=
  [[0, 6, 26, 34, 57, 63],
   [0, 6, 26, 34, 59, 61],
   [0, 6, 28, 34, 59, 59],
   [0, 6, 30, 32, 59, 59],
   [0, 6, 30, 34, 57, 59],
   [0, 6, 32, 58, 59, 63],
   [0, 6, 32, 59, 59, 62],
   [0, 6, 34, 56, 59, 63]]
private theorem case30_p2_block4_ok : case30_p2_block4.all case30_p2_check = true := by decide +kernel

private def case30_p2_block5 : List (List Nat) :=
  [[0, 6, 34, 57, 58, 63],
   [0, 6, 34, 57, 59, 62],
   [0, 6, 34, 58, 59, 61],
   [0, 6, 34, 59, 59, 60],
   [0, 8, 34, 34, 63, 63],
   [0, 8, 34, 38, 59, 63],
   [0, 8, 34, 50, 63, 63],
   [0, 8, 34, 54, 59, 63]]
private theorem case30_p2_block5_ok : case30_p2_block5.all case30_p2_check = true := by decide +kernel

private def case30_p2_block6 : List (List Nat) :=
  [[0, 8, 38, 50, 59, 63],
   [0, 10, 18, 38, 59, 61],
   [0, 10, 22, 34, 59, 61],
   [0, 10, 32, 34, 63, 63],
   [0, 10, 32, 38, 59, 63],
   [0, 10, 32, 50, 63, 63],
   [0, 10, 32, 54, 59, 63],
   [0, 10, 34, 38, 57, 63]]
private theorem case30_p2_block6_ok : case30_p2_block6.all case30_p2_check = true := by decide +kernel

private def case30_p2_block7 : List (List Nat) :=
  [[0, 10, 34, 38, 59, 61],
   [0, 10, 34, 48, 63, 63],
   [0, 10, 34, 54, 57, 63],
   [0, 10, 34, 54, 59, 61],
   [0, 10, 38, 48, 59, 63],
   [0, 10, 38, 50, 57, 63],
   [0, 10, 38, 50, 59, 61],
   [0, 12, 34, 34, 59, 63]]
private theorem case30_p2_block7_ok : case30_p2_block7.all case30_p2_check = true := by decide +kernel

private def case30_p2_block8 : List (List Nat) :=
  [[0, 12, 34, 38, 59, 59],
   [0, 12, 34, 50, 59, 63],
   [0, 12, 34, 54, 59, 59],
   [0, 12, 38, 50, 59, 59],
   [0, 14, 18, 34, 59, 61],
   [0, 14, 32, 34, 59, 63],
   [0, 14, 32, 38, 59, 59],
   [0, 14, 32, 50, 59, 63]]
private theorem case30_p2_block8_ok : case30_p2_block8.all case30_p2_check = true := by decide +kernel

private def case30_p2_block9 : List (List Nat) :=
  [[0, 14, 32, 54, 59, 59],
   [0, 14, 34, 34, 57, 63],
   [0, 14, 34, 34, 59, 61],
   [0, 14, 34, 38, 57, 59],
   [0, 14, 34, 48, 59, 63],
   [0, 14, 34, 50, 57, 63],
   [0, 14, 34, 50, 59, 61],
   [0, 14, 34, 54, 57, 59]]
private theorem case30_p2_block9_ok : case30_p2_block9.all case30_p2_check = true := by decide +kernel

private def case30_p2_block10 : List (List Nat) :=
  [[0, 14, 38, 48, 59, 59],
   [0, 14, 38, 50, 57, 59],
   [0, 18, 34, 38, 59, 61],
   [0, 22, 34, 34, 59, 61],
   [0, 24, 34, 34, 63, 63],
   [0, 24, 34, 38, 59, 63],
   [0, 26, 32, 34, 63, 63],
   [0, 26, 32, 38, 59, 63]]
private theorem case30_p2_block10_ok : case30_p2_block10.all case30_p2_check = true := by decide +kernel

private def case30_p2_block11 : List (List Nat) :=
  [[0, 26, 34, 38, 57, 63],
   [0, 26, 34, 38, 59, 61],
   [0, 28, 34, 34, 59, 63],
   [0, 28, 34, 38, 59, 59],
   [0, 30, 32, 34, 59, 63],
   [0, 30, 32, 38, 59, 59],
   [0, 30, 34, 34, 57, 63],
   [0, 30, 34, 34, 59, 61]]
private theorem case30_p2_block11_ok : case30_p2_block11.all case30_p2_check = true := by decide +kernel

private def case30_p2_block12 : List (List Nat) :=
  [[0, 30, 34, 38, 57, 59],
   [2, 2, 24, 32, 63, 63],
   [2, 2, 24, 38, 57, 63],
   [2, 2, 24, 38, 59, 61],
   [2, 2, 28, 32, 59, 63],
   [2, 2, 28, 38, 57, 59],
   [2, 2, 30, 32, 57, 63],
   [2, 2, 30, 32, 59, 61]]
private theorem case30_p2_block12_ok : case30_p2_block12.all case30_p2_check = true := by decide +kernel

private def case30_p2_block13 : List (List Nat) :=
  [[2, 2, 32, 56, 63, 63],
   [2, 2, 32, 57, 62, 63],
   [2, 2, 32, 59, 60, 63],
   [2, 2, 32, 59, 61, 62],
   [2, 2, 38, 56, 57, 63],
   [2, 2, 38, 56, 59, 61],
   [2, 2, 38, 57, 59, 60],
   [2, 6, 24, 32, 59, 63]]
private theorem case30_p2_block13_ok : case30_p2_block13.all case30_p2_check = true := by decide +kernel

private def case30_p2_block14 : List (List Nat) :=
  [[2, 6, 24, 34, 57, 63],
   [2, 6, 24, 34, 59, 61],
   [2, 6, 26, 32, 57, 63],
   [2, 6, 26, 32, 59, 61],
   [2, 6, 28, 32, 59, 59],
   [2, 6, 28, 34, 57, 59],
   [2, 6, 30, 32, 57, 59],
   [2, 6, 32, 56, 59, 63]]
private theorem case30_p2_block14_ok : case30_p2_block14.all case30_p2_check = true := by decide +kernel

private def case30_p2_block15 : List (List Nat) :=
  [[2, 6, 32, 57, 58, 63],
   [2, 6, 32, 57, 59, 62],
   [2, 6, 32, 58, 59, 61],
   [2, 6, 32, 59, 59, 60],
   [2, 6, 34, 56, 57, 63],
   [2, 6, 34, 56, 59, 61],
   [2, 6, 34, 57, 59, 60],
   [2, 8, 18, 38, 59, 61]]
private theorem case30_p2_block15_ok : case30_p2_block15.all case30_p2_check = true := by decide +kernel

private def case30_p2_block16 : List (List Nat) :=
  [[2, 8, 22, 34, 59, 61],
   [2, 8, 32, 34, 63, 63],
   [2, 8, 32, 38, 59, 63],
   [2, 8, 32, 50, 63, 63],
   [2, 8, 32, 54, 59, 63],
   [2, 8, 34, 38, 57, 63],
   [2, 8, 34, 38, 59, 61],
   [2, 8, 34, 48, 63, 63]]
private theorem case30_p2_block16_ok : case30_p2_block16.all case30_p2_check = true := by decide +kernel

private def case30_p2_block17 : List (List Nat) :=
  [[2, 8, 34, 54, 57, 63],
   [2, 8, 34, 54, 59, 61],
   [2, 8, 38, 48, 59, 63],
   [2, 8, 38, 50, 57, 63],
   [2, 8, 38, 50, 59, 61],
   [2, 10, 16, 38, 59, 61],
   [2, 10, 22, 32, 59, 61],
   [2, 10, 32, 32, 63, 63]]
private theorem case30_p2_block17_ok : case30_p2_block17.all case30_p2_check = true := by decide +kernel

private def case30_p2_block18 : List (List Nat) :=
  [[2, 10, 32, 38, 57, 63],
   [2, 10, 32, 38, 59, 61],
   [2, 10, 32, 48, 63, 63],
   [2, 10, 32, 54, 57, 63],
   [2, 10, 32, 54, 59, 61],
   [2, 10, 38, 48, 57, 63],
   [2, 10, 38, 48, 59, 61],
   [2, 12, 32, 34, 59, 63]]
private theorem case30_p2_block18_ok : case30_p2_block18.all case30_p2_check = true := by decide +kernel

private def case30_p2_block19 : List (List Nat) :=
  [[2, 12, 32, 38, 59, 59],
   [2, 12, 32, 50, 59, 63],
   [2, 12, 32, 54, 59, 59],
   [2, 12, 34, 38, 57, 59],
   [2, 12, 34, 48, 59, 63],
   [2, 12, 34, 54, 57, 59],
   [2, 12, 38, 48, 59, 59],
   [2, 12, 38, 50, 57, 59]]
private theorem case30_p2_block19_ok : case30_p2_block19.all case30_p2_check = true := by decide +kernel

private def case30_p2_block20 : List (List Nat) :=
  [[2, 14, 16, 34, 59, 61],
   [2, 14, 18, 32, 59, 61],
   [2, 14, 32, 32, 59, 63],
   [2, 14, 32, 34, 57, 63],
   [2, 14, 32, 34, 59, 61],
   [2, 14, 32, 38, 57, 59],
   [2, 14, 32, 48, 59, 63],
   [2, 14, 32, 50, 57, 63]]
private theorem case30_p2_block20_ok : case30_p2_block20.all case30_p2_check = true := by decide +kernel

private def case30_p2_block21 : List (List Nat) :=
  [[2, 14, 32, 50, 59, 61],
   [2, 14, 32, 54, 57, 59],
   [2, 14, 34, 48, 57, 63],
   [2, 14, 34, 48, 59, 61],
   [2, 14, 38, 48, 57, 59],
   [2, 16, 34, 38, 59, 61],
   [2, 18, 32, 38, 59, 61],
   [2, 22, 32, 34, 59, 61]]
private theorem case30_p2_block21_ok : case30_p2_block21.all case30_p2_check = true := by decide +kernel

private def case30_p2_block22 : List (List Nat) :=
  [[2, 24, 32, 34, 63, 63],
   [2, 24, 32, 38, 59, 63],
   [2, 24, 34, 38, 57, 63],
   [2, 24, 34, 38, 59, 61],
   [2, 26, 32, 32, 63, 63],
   [2, 26, 32, 38, 57, 63],
   [2, 26, 32, 38, 59, 61],
   [2, 28, 32, 34, 59, 63]]
private theorem case30_p2_block22_ok : case30_p2_block22.all case30_p2_check = true := by decide +kernel

private def case30_p2_block23 : List (List Nat) :=
  [[2, 28, 32, 38, 59, 59],
   [2, 28, 34, 38, 57, 59],
   [2, 30, 32, 32, 59, 63],
   [2, 30, 32, 34, 57, 63],
   [2, 30, 32, 34, 59, 61],
   [2, 30, 32, 38, 57, 59],
   [6, 8, 18, 34, 59, 61],
   [6, 8, 32, 34, 59, 63]]
private theorem case30_p2_block23_ok : case30_p2_block23.all case30_p2_check = true := by decide +kernel

private def case30_p2_block24 : List (List Nat) :=
  [[6, 8, 32, 50, 59, 63],
   [6, 8, 34, 34, 57, 63],
   [6, 8, 34, 34, 59, 61],
   [6, 8, 34, 48, 59, 63],
   [6, 8, 34, 50, 57, 63],
   [6, 8, 34, 50, 59, 61],
   [6, 10, 16, 34, 59, 61],
   [6, 10, 18, 32, 59, 61]]
private theorem case30_p2_block24_ok : case30_p2_block24.all case30_p2_check = true := by decide +kernel

private def case30_p2_block25 : List (List Nat) :=
  [[6, 10, 32, 32, 59, 63],
   [6, 10, 32, 34, 57, 63],
   [6, 10, 32, 34, 59, 61],
   [6, 10, 32, 48, 59, 63],
   [6, 10, 32, 50, 57, 63],
   [6, 10, 32, 50, 59, 61],
   [6, 10, 34, 48, 57, 63],
   [6, 10, 34, 48, 59, 61]]
private theorem case30_p2_block25_ok : case30_p2_block25.all case30_p2_check = true := by decide +kernel

private def case30_p2_block26 : List (List Nat) :=
  [[6, 12, 32, 34, 59, 59],
   [6, 12, 32, 50, 59, 59],
   [6, 12, 34, 34, 57, 59],
   [6, 12, 34, 48, 59, 59],
   [6, 12, 34, 50, 57, 59],
   [6, 14, 32, 32, 59, 59],
   [6, 14, 32, 34, 57, 59],
   [6, 14, 32, 48, 59, 59]]
private theorem case30_p2_block26_ok : case30_p2_block26.all case30_p2_check = true := by decide +kernel

private def case30_p2_block27 : List (List Nat) :=
  [[6, 14, 32, 50, 57, 59],
   [6, 14, 34, 48, 57, 59],
   [6, 16, 34, 34, 59, 61],
   [6, 18, 32, 34, 59, 61],
   [6, 24, 32, 34, 59, 63],
   [6, 24, 34, 34, 57, 63],
   [6, 24, 34, 34, 59, 61],
   [6, 26, 32, 32, 59, 63]]
private theorem case30_p2_block27_ok : case30_p2_block27.all case30_p2_check = true := by decide +kernel

private def case30_p2_block28 : List (List Nat) :=
  [[6, 26, 32, 34, 57, 63],
   [6, 26, 32, 34, 59, 61],
   [6, 28, 32, 34, 59, 59],
   [6, 28, 34, 34, 57, 59],
   [6, 30, 32, 32, 59, 59],
   [6, 30, 32, 34, 57, 59],
   [8, 16, 34, 34, 63, 63],
   [8, 16, 34, 38, 59, 63]]
private theorem case30_p2_block28_ok : case30_p2_block28.all case30_p2_check = true := by decide +kernel

private def case30_p2_block29 : List (List Nat) :=
  [[8, 18, 27, 34, 38, 61],
   [8, 18, 32, 34, 63, 63],
   [8, 18, 32, 38, 59, 63],
   [8, 18, 34, 38, 45, 59],
   [8, 18, 34, 38, 51, 61],
   [8, 18, 34, 38, 57, 63],
   [8, 18, 34, 38, 59, 60],
   [8, 22, 27, 34, 34, 61]]
private theorem case30_p2_block29_ok : case30_p2_block29.all case30_p2_check = true := by decide +kernel

private def case30_p2_block30 : List (List Nat) :=
  [[8, 22, 32, 34, 59, 63],
   [8, 22, 34, 34, 45, 59],
   [8, 22, 34, 34, 51, 61],
   [8, 22, 34, 34, 57, 63],
   [8, 22, 34, 34, 59, 60],
   [10, 16, 27, 34, 38, 61],
   [10, 16, 32, 34, 63, 63],
   [10, 16, 32, 38, 59, 63]]
private theorem case30_p2_block30_ok : case30_p2_block30.all case30_p2_check = true := by decide +kernel

private def case30_p2_block31 : List (List Nat) :=
  [[10, 16, 34, 38, 45, 59],
   [10, 16, 34, 38, 51, 61],
   [10, 16, 34, 38, 57, 63],
   [10, 16, 34, 38, 59, 60],
   [10, 18, 27, 32, 38, 61],
   [10, 18, 32, 32, 63, 63],
   [10, 18, 32, 38, 45, 59],
   [10, 18, 32, 38, 51, 61]]
private theorem case30_p2_block31_ok : case30_p2_block31.all case30_p2_check = true := by decide +kernel

private def case30_p2_block32 : List (List Nat) :=
  [[10, 18, 32, 38, 57, 63],
   [10, 18, 32, 38, 59, 60],
   [10, 22, 27, 32, 34, 61],
   [10, 22, 32, 32, 59, 63],
   [10, 22, 32, 34, 45, 59],
   [10, 22, 32, 34, 51, 61],
   [10, 22, 32, 34, 57, 63],
   [10, 22, 32, 34, 59, 60]]
private theorem case30_p2_block32_ok : case30_p2_block32.all case30_p2_check = true := by decide +kernel

private def case30_p2_block33 : List (List Nat) :=
  [[12, 16, 34, 34, 59, 63],
   [12, 16, 34, 38, 59, 59],
   [12, 18, 32, 34, 59, 63],
   [12, 18, 32, 38, 59, 59],
   [12, 18, 34, 38, 57, 59],
   [12, 22, 32, 34, 59, 59],
   [12, 22, 34, 34, 57, 59],
   [14, 16, 27, 34, 34, 61]]
private theorem case30_p2_block33_ok : case30_p2_block33.all case30_p2_check = true := by decide +kernel

private def case30_p2_block34 : List (List Nat) :=
  [[14, 16, 32, 34, 59, 63],
   [14, 16, 32, 38, 59, 59],
   [14, 16, 34, 34, 45, 59],
   [14, 16, 34, 34, 51, 61],
   [14, 16, 34, 34, 57, 63],
   [14, 16, 34, 34, 59, 60],
   [14, 16, 34, 38, 57, 59],
   [14, 18, 27, 32, 34, 61]]
private theorem case30_p2_block34_ok : case30_p2_block34.all case30_p2_check = true := by decide +kernel

private def case30_p2_block35 : List (List Nat) :=
  [[14, 18, 32, 32, 59, 63],
   [14, 18, 32, 34, 45, 59],
   [14, 18, 32, 34, 51, 61],
   [14, 18, 32, 34, 57, 63],
   [14, 18, 32, 34, 59, 60],
   [14, 18, 32, 38, 57, 59],
   [14, 22, 32, 32, 59, 59],
   [14, 22, 32, 34, 57, 59]]
private theorem case30_p2_block35_ok : case30_p2_block35.all case30_p2_check = true := by decide +kernel

def case30_p2_keys : List (List Nat) :=
  case30_p2_block0 ++
  case30_p2_block1 ++
  case30_p2_block2 ++
  case30_p2_block3 ++
  case30_p2_block4 ++
  case30_p2_block5 ++
  case30_p2_block6 ++
  case30_p2_block7 ++
  case30_p2_block8 ++
  case30_p2_block9 ++
  case30_p2_block10 ++
  case30_p2_block11 ++
  case30_p2_block12 ++
  case30_p2_block13 ++
  case30_p2_block14 ++
  case30_p2_block15 ++
  case30_p2_block16 ++
  case30_p2_block17 ++
  case30_p2_block18 ++
  case30_p2_block19 ++
  case30_p2_block20 ++
  case30_p2_block21 ++
  case30_p2_block22 ++
  case30_p2_block23 ++
  case30_p2_block24 ++
  case30_p2_block25 ++
  case30_p2_block26 ++
  case30_p2_block27 ++
  case30_p2_block28 ++
  case30_p2_block29 ++
  case30_p2_block30 ++
  case30_p2_block31 ++
  case30_p2_block32 ++
  case30_p2_block33 ++
  case30_p2_block34 ++
  case30_p2_block35

theorem case30_p2_win (key : List Nat) (h : key ∈ case30_p2_keys) :
    Won case30_p2_adj case30_p2_mark (fun x c => (Orbits.col key c).testBit x.val) := by
  have all : case30_p2_keys.all case30_p2_check = true := by
    simp only [case30_p2_keys,List.all_append,
      case30_p2_block0_ok, case30_p2_block1_ok, case30_p2_block2_ok, case30_p2_block3_ok, case30_p2_block4_ok, case30_p2_block5_ok, case30_p2_block6_ok, case30_p2_block7_ok, case30_p2_block8_ok, case30_p2_block9_ok, case30_p2_block10_ok, case30_p2_block11_ok, case30_p2_block12_ok, case30_p2_block13_ok, case30_p2_block14_ok, case30_p2_block15_ok, case30_p2_block16_ok, case30_p2_block17_ok, case30_p2_block18_ok, case30_p2_block19_ok, case30_p2_block20_ok, case30_p2_block21_ok, case30_p2_block22_ok, case30_p2_block23_ok, case30_p2_block24_ok, case30_p2_block25_ok, case30_p2_block26_ok, case30_p2_block27_ok, case30_p2_block28_ok, case30_p2_block29_ok, case30_p2_block30_ok, case30_p2_block31_ok, case30_p2_block32_ok, case30_p2_block33_ok, case30_p2_block34_ok, case30_p2_block35_ok,Bool.and_self]
  have ck := List.all_eq_true.mp all key h
  unfold case30_p2_check at ck
  rw [fastInward_eq, fastSlice_eq] at ck
  exact verify_sound _ _ _ case30_p2_valid _ _ ck

end Recolor.Terminal
