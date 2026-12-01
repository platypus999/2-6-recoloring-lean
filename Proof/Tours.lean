import Promotion

namespace Promotion.Graph
variable {W : Type} (B : Graph W)

/-- A cyclic enumeration of all neighbors in one of the two orientations of
a triangulation. The successor of an oriented edge selects its third vertex. -/
structure Tour (turn : W → W → W) (n : Nat) (u : W) where
  val : Nat → W
  pos : 0 < n
  edge : ∀ j, j < n → B.adj u (val j)
  next : ∀ j, j < n → turn u (val j) = val ((j+1)%n)
  injective : ∀ i j, i < n → j < n → val i = val j → i = j
  complete : ∀ v, B.adj u v → ∃ i < n, val i = v

/-- Face incidence and neighbor order for one fixed orientation. The
faciality condition is needed only at strictly interior vertices. -/
structure Rotation (interior : W → Prop) where
  degree : W → Nat
  turn : W → W → W
  triEdge : ∀ {u v}, B.adj u v → B.adj v (turn u v)
  rotate : ∀ {u v}, B.adj u v → turn v (turn u v) = u ∧ turn (turn u v) u = v
  tour : ∀ {u v}, B.adj u v → B.Tour turn (degree u) u
  start : ∀ {u v} (h : B.adj u v), (tour h).val 0 = v
  facial : ∀ {u a b}, interior u → B.adj u a → B.adj u b → B.adj a b →
    turn u a = b ∨ turn u b = a

def prev (n i : Nat) := (i + n - 1) % n
def succ (n i : Nat) := (i + 1) % n

theorem prev_lt {n} (hn : 0 < n) (i : Nat) : prev n i < n := Nat.mod_lt _ hn
theorem succ_lt {n} (hn : 0 < n) (i : Nat) : succ n i < n := Nat.mod_lt _ hn

theorem succ_prev {i n : Nat} (hi : i < n) : succ n (prev n i) = i := by
  have hn : n - 1 + 1 = n := by omega
  unfold prev succ
  rw [Nat.mod_add_mod]
  have h : i+n-1+1 = i+n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

variable {B} {inside : W → Prop}

theorem Rotation.turn_inj (R : B.Rotation inside) {u a b} (ha : B.adj u a)
    (hb : B.adj u b) (eq : R.turn u a = R.turn u b) : a = b :=
  (R.rotate ha).2.symm.trans ((congrArg (fun z => R.turn z u) eq).trans (R.rotate hb).2)

/-- Names used to match the outer vertices across adjacent stars. A seam
is the third vertex of the outside triangle on a wheel edge. -/
inductive Key where
  | hub
  | spoke (i : Nat)
  | seam (i : Nat)
  | outer (i j : Nat)
  deriving Repr, DecidableEq, BEq

/-- The slot number follows the rotation starting from the hub. -/
def slotKey (n i m j : Nat) : Key :=
  if j = 0 then .hub
  else if j = 1 then .spoke (prev n i)
  else if j = m-1 then .spoke (succ n i)
  else if j = 2 then .seam (prev n i)
  else if j = m-2 then .seam i
  else .outer i j

namespace Rotation
variable (R : B.Rotation inside) {n : Nat} {c : W} (H : B.Tour R.turn n c)

noncomputable def orbit (i : Nat) (hi : i < n) : B.Tour R.turn (R.degree (H.val i)) (H.val i) :=
  R.tour (B.sym (H.edge i hi))

theorem orbit_zero (i : Nat) (hi : i < n) : (R.orbit H i hi).val 0 = c :=
  R.start _

noncomputable def interpret : Key → W
  | .hub => c
  | .spoke i => H.val i
  | .seam i => R.turn (H.val (succ n i)) (H.val i)
  | .outer i j => if hi : i < n then (R.orbit H i hi).val j else c

/-- Every slot of the star around a selected rim vertex has the indicated
abstract name. In particular the two charts on either side of a seam agree. -/
theorem slot_interpret (i m j : Nat) (hi : i < n) (hm : 5 ≤ m)
    (degree : R.degree (H.val i) = m) (hj : j < m) :
    R.interpret H (slotKey n i m j) = (R.orbit H i hi).val j := by
  let t := R.orbit H i hi
  have hpos : 0 < n := H.pos
  have tzero : t.val 0 = c := R.orbit_zero H i hi
  have tnext (k : Nat) (hk : k < m) : R.turn (H.val i) (t.val k) = t.val ((k+1)%m) := by
    simpa [degree] using t.next k (degree ▸ hk)
  have tedge (k : Nat) (hk : k < m) := t.edge k (degree ▸ hk)
  have prevStep : R.turn c (H.val (prev n i)) = H.val i := by
    exact (H.next (prev n i) (prev_lt hpos i)).trans (congrArg H.val (succ_prev hi))
  have nextStep := H.next i hi
  change R.turn c (H.val i) = H.val (succ n i) at nextStep
  have first : t.val 1 = H.val (prev n i) := by
    have h1 := tnext 0 (by omega)
    have rot := (R.rotate (H.edge (prev n i) (prev_lt hpos i))).2
    rw [prevStep] at rot
    simpa [tzero, Nat.mod_eq_of_lt (show 1 < m by omega), rot] using h1.symm
  have last : t.val (m-1) = H.val (succ n i) := by
    have hl := tnext (m-1) (by omega)
    have heq : m-1+1 = m := by omega
    rw [heq, Nat.mod_self, tzero] at hl
    have rot := (R.rotate (H.edge i hi)).1
    rw [nextStep] at rot
    have e := R.triEdge (H.edge i hi)
    rw [nextStep] at e
    exact R.turn_inj (tedge (m-1) (by omega)) e (hl.trans rot.symm)
  unfold slotKey
  split
  · rename_i eq; subst j; exact tzero.symm
  split
  · rename_i eq; subst j; exact first.symm
  split
  · rename_i eq; subst j; exact last.symm
  split
  · rename_i eq; subst j
    have hs := tnext 1 (by omega)
    rw [Nat.mod_eq_of_lt (show 1+1 < m by omega), first] at hs
    simpa [interpret, succ_prev hi] using hs
  split
  · rename_i eq; subst j
    have h := tnext (m-2) (by omega)
    have heq : m-2+1 = m-1 := by omega
    rw [heq, Nat.mod_eq_of_lt (by omega), last] at h
    have rot := (R.rotate (tedge (m-2) (by omega))).2
    rw [h] at rot
    exact rot
  · simp [interpret, hi, t]

end Rotation
end Promotion.Graph
