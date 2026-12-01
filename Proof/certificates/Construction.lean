import reducibility.Semantics
import unavoidability.Spec

/-! The wheel and the successive outer-face expansions of Definition 16.
Zero in a word is a blank. Edges use global vertex labels; the final patch
reindexes the two vertex classes by position in their respective lists. -/
namespace Recolor.Catalog

abbrev Edge := Nat × Nat

def edge (u v : Nat) : Edge := (min u v, max u v)

structure Drawing where
  inner : List Nat
  boundary : List Nat
  edges : List Edge
  next : Nat
  valid : Bool
  deriving Repr

def wheel (d : Nat) : Drawing :=
  let rim := (List.range d).map (· + 1)
  let spokes := rim.map (edge 0)
  let cycle := (List.range d).map fun i => edge (i + 1) ((i + 1) % d + 1)
  ⟨[0], rim, spokes ++ cycle, d + 1, d ≥ 5⟩

def expand (s : Drawing) (v desired : Nat) : Drawing :=
  if desired = 0 then s else
  let bs := s.boundary
  let j := bs.idxOf v
  let a := bs[(j + bs.length - 1) % bs.length]?.getD 0
  let b := bs[(j + 1) % bs.length]?.getD 0
  let degree := (s.edges.filter fun e => e.1 == v || e.2 == v).length
  let m := desired - degree
  let fresh := (List.range m).map (s.next + ·)
  let arc := List.zipWith edge (a :: fresh) (fresh ++ [b])
  let spokes := fresh.map (edge v)
  { inner := s.inner ++ [v]
    boundary := bs.take j ++ fresh ++ bs.drop (j+1)
    edges := (s.edges ++ arc ++ spokes).eraseDups
    next := s.next + m
    valid := s.valid && j < bs.length && 3 ≤ bs.length && degree ≤ desired &&
      a != b && (m != 0 || !s.edges.contains (edge a b)) }

def build (spec : Nat × List Nat) : Drawing :=
  (List.range spec.1).foldl (fun s i => expand s (i+1) (spec.2[i]?.getD 0)) (wheel spec.1)

abbrev Drawing.X (s : Drawing) := Fin s.inner.length
abbrev Drawing.R (s : Drawing) := Fin s.boundary.length

def Drawing.xx (s : Drawing) (i j : Nat) : Bool :=
  s.edges.contains (edge (s.inner[i]?.getD 0) (s.inner[j]?.getD 0))

def Drawing.ringNeighbors (s : Drawing) (i : Nat) : List s.R :=
  (List.finRange s.boundary.length).filter fun j =>
    s.edges.contains (edge (s.inner[i]?.getD 0) s.boundary[j])

def Drawing.rr (s : Drawing) (i j : s.R) : Bool :=
  s.edges.contains (edge s.boundary[i] s.boundary[j])

def Drawing.patch (s : Drawing) : Patch s.X s.R where
  inner := fun x y => x.val ≠ y.val ∧ s.xx x y = true
  cross := fun x r => r ∈ s.ringNeighbors x
  ring := fun r t => s.rr r t = true

def wellFormed (spec : Nat × List Nat) : Bool :=
  let s := build spec
  let nb := s.boundary.length
  let degree := fun x : Nat => (s.edges.filter fun e => e.1 == x || e.2 == x).length
  s.valid && 3 ≤ nb && (s.inner ++ s.boundary).eraseDups.length == s.next &&
    s.inner.length + nb == s.next && (s.inner ++ s.boundary).all (· < s.next) &&
    s.edges.all (fun e => e.1 < e.2 && e.2 < s.next) &&
    degree 0 == spec.1 &&
    (List.range spec.1).all (fun i => let d := spec.2[i]?.getD 0; d == 0 || degree (i+1) == d) &&
    (List.finRange nb).all (fun i => (List.finRange nb).all fun j =>
      s.rr i j == (((i.val+1)%nb == j.val) || ((j.val+1)%nb == i.val)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem catalog_wellFormed : Discharging.catalog.all wellFormed = true := by decide +kernel

end Recolor.Catalog
