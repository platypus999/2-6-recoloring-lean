import Std

namespace Recolor.Discharging

/-- The four neighbour degree classes in Lemma 21. -/
inductive Degree where
  | five | six | seven | eightPlus
  deriving DecidableEq, Repr

open Degree

def degreeClass (n : Nat) : Degree :=
  if n ≤ 5 then five else if n = 6 then six else if n = 7 then seven else eightPlus

/-- Entries are actual degrees. Zero stands for a blank. Trailing blanks are implicit. -/
def catalog : List (Nat × List Nat) :=
  [(5,[5,5]), (5,[5,6,5]), (5,[5,6,6]), (5,[5,6,7,5]), (5,[5,6,7,6,7]),
   (6,[5,5,5]), (6,[5,5,6]), (5,[6,5,6]), (5,[5,7,5]), (5,[5,7,6,6]),
   (5,[6,6,6,6,6]), (5,[6,6,6,6,7]), (6,[5,5,0,5]), (6,[5,6,5,6]),
   (6,[5,6,5,0,5]), (6,[5,6,6,0,5]), (6,[6,5,6,6]), (7,[5,5,5]),
   (7,[5,5,6,5]), (7,[5,5,6,6]), (7,[5,5,6,7,5]), (7,[5,0,5,5,6]),
   (7,[5,5,7,5,5]), (7,[5,5,7,6,5]), (7,[5,5,0,5,6,5]), (7,[5,5,0,5,7,5]),
   (7,[5,6,5,6]), (7,[5,6,5,0,5,6]), (7,[5,6,6,5,6]), (7,[6,5,6,6,6]),
   (7,[5,7,5,6,6]), (8,[5,5,5,5]), (8,[5,5,5,6,6]), (8,[5,0,5,5,5,6]),
   (8,[5,5,5,0,5,5]), (8,[5,5,6,5,5]), (8,[5,5,6,5,6]), (8,[6,5,5,6,6,5]),
   (8,[5,5,7,5,6,5]), (8,[5,6,5,6,5,6]), (9,[5,5,5,5,5]), (9,[5,5,6,5,5]),
   (10,[5,5,5,5,5,5])]

/-- Fourteen times the outgoing flow of Definition 19. All flows are exact integers. -/
def flow (sender receiver a b : Degree) : Int :=
  match sender, receiver with
  | five, five => 0
  | five, six => 2
  | five, seven => 4
  | five, eightPlus => 6
  | six, seven | six, eightPlus => 2
  | seven, five => (if a = eightPlus then 1 else 0) + (if b = eightPlus then 1 else 0)
  | eightPlus, five =>
    if (a = five ∧ b = seven) ∨ (a = seven ∧ b = five) then 1
    else (if a = eightPlus then 1 else 0) + (if b = eightPlus then 1 else 0)
  | _, _ => 0

def gain (c x a b : Degree) : Int := flow x c a b - flow c x a b

/-- The two adjacent neighbours determine the third vertices in the incident triangle faces. -/
def sumGains (c : Nat) (ring : List Degree) (i : Nat) : List Degree → Int
  | [] => 0
  | x :: xs =>
    gain (degreeClass c) x (ring[(i + c - 1) % c]?.getD five) (ring[(i + 1) % c]?.getD five) +
      sumGains c ring (i + 1) xs

/-- Fourteen times the final charge of the centre. -/
def finalCharge (c : Nat) (ring : List Degree) : Int :=
  14 * (6 - (c : Int)) + sumGains c ring 0 ring

/-- Read index `i` of a specification, with implicit right padding. -/
def entry (word : List Nat) (i : Nat) := word[i]?.getD 0

/-- Constraints at one index, including the extra condition on an isolated blank. -/
def fitsEntry (c : Nat) (word : List Nat) (i : Nat) (d : Degree) : Bool :=
  let e := entry word i
  if e != 0 then d == degreeClass e
  else if entry word ((i + c - 1) % c) != 0 && entry word ((i + 1) % c) != 0 then d != five
  else true

/-- Align the cyclic sequence of neighbours with a rotation or reversal of the specification. -/
def aligned (c : Nat) (word : List Nat) (d : List Degree) (s : Nat) (rev : Bool) : Bool :=
  (List.range c).all fun i => fitsEntry c word i (d[(s + (if rev then c - i else i)) % c]?.getD five)

def appears (c : Nat) (d : List Degree) : Bool :=
  catalog.any fun (k, word) => k == c && (List.range c).any fun s =>
    aligned c word d s false || aligned c word d s true

end Recolor.Discharging
