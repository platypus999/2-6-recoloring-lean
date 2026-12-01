import certificates.BitVerify
namespace Recolor.BitKernel
def tile (w b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => b ||| ((tile w b k) <<< w)

def stripe (i : Nat) (c : Color) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let w := 6^n
    if i = n then ((2^w)-1) <<< (c.val*w)
    else tile w (stripe i c n) 6

def fastSlice (n : Nat) (i : Fin n) (c : Color) := stripe i.val c n

def badPair (n : Nat) (x y : Fin n) :=
  unionBits ((List.finRange 6).map fun c => fastSlice n x c &&& fastSlice n y c)

def fastInward {n} (adj : Graph n) (x : Fin n) :=
  (2^(6^n)-1) ^^^ unionBits ((List.finRange n).map fun y =>
    if adj x y || adj y x then badPair n x y else 0)

end Recolor.BitKernel
