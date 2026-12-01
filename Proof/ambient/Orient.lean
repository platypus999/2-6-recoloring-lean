import Tours
import Mathlib.Data.Nat.ModEq

namespace Promotion.Graph
variable {V : Type} {B : Promotion.Graph V} {inside : V → Prop}
variable {turn : V → V → V} {n : Nat} {c : V}

def Tour.shift (T : B.Tour turn n c) (s : Nat) (hs : s < n) : B.Tour turn n c where
  val i := T.val ((s+i)%n)
  pos := T.pos
  edge i _ := T.edge _ (Nat.mod_lt _ T.pos)
  next := by
    intro i _
    rw [T.next _ (Nat.mod_lt _ T.pos), Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  injective := by
    intro i j hi hj eq
    have h : s+i ≡ s+j [MOD n] := T.injective _ _ (Nat.mod_lt _ T.pos) (Nat.mod_lt _ T.pos) eq
    have hi' : i ≡ j [MOD n] := Nat.ModEq.add_left_cancel Nat.ModEq.rfl h
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hi'
  complete := by
    intro v hv
    obtain ⟨i, hi, eq⟩ := T.complete _ hv
    refine ⟨(i+n-s)%n, Nat.mod_lt _ T.pos, ?_⟩
    rw [Nat.add_mod_mod, show s+(i+n-s) = i+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi, eq]

def revIndex (n i : Nat) := (n-i)%n

theorem revIndex_twice {i n} (hi : i < n) : revIndex n (revIndex n i) = i := by
  by_cases h : i = 0
  · subst i; simp [revIndex]
  simp [revIndex, Nat.mod_eq_of_lt (show n-i < n by omega), Nat.sub_sub_self (by omega : i ≤ n),
    Nat.mod_eq_of_lt hi]

theorem succ_rev_succ {i n} (hi : i < n) : succ n (revIndex n (succ n i)) = revIndex n i := by
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ n by omega) with eq | lt
  · subst n; simp [succ, revIndex]
  · have h : n-(i+1)+1 = n-i := by omega
    simp only [succ, revIndex, Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt (show n-(i+1) < n by omega), h]

def Tour.flip (R : B.Rotation inside) (T : B.Tour R.turn n c) :
    B.Tour (fun u v => R.turn v u) n c where
  val j := T.val (revIndex n j)
  pos := T.pos
  edge j _ := T.edge _ (Nat.mod_lt _ T.pos)
  next := by
    intro i hi
    let k := revIndex n (succ n i)
    have hk : k < n := Nat.mod_lt _ T.pos
    have step := T.next k hk
    change R.turn c (T.val k) = T.val (succ n k) at step
    rw [show succ n k = revIndex n i from succ_rev_succ hi] at step
    have rot := (R.rotate (T.edge k hk)).2
    rwa [step] at rot
  injective := by
    intro i j hi hj h
    have he := congrArg (revIndex n) (T.injective _ _ (Nat.mod_lt _ T.pos) (Nat.mod_lt _ T.pos) h)
    change revIndex n (revIndex n i) = revIndex n (revIndex n j) at he
    simpa only [revIndex_twice hi, revIndex_twice hj] using he
  complete := by
    intro v h
    obtain ⟨i,hi,eq⟩ := T.complete _ h
    exact ⟨_, Nat.mod_lt _ T.pos, (congrArg T.val (revIndex_twice hi)).trans eq⟩

def Rotation.flip (R : B.Rotation inside) : B.Rotation inside where
  degree := R.degree
  turn u v := R.turn v u
  triEdge := by
    intro u v h
    have e := R.triEdge (R.triEdge (B.sym h))
    rw [(R.rotate (B.sym h)).1] at e
    exact B.sym e
  rotate := fun h => ⟨(R.rotate (B.sym h)).2, (R.rotate (B.sym h)).1⟩
  tour := fun h => (R.tour h).flip R
  start := fun h => by simpa only [Tour.flip, revIndex, Nat.sub_zero, Nat.mod_self] using R.start h
  facial := by
    intro u a b i ua ub ab
    rcases R.facial i ua ub ab with e | e
    · exact .inr (e ▸ (R.rotate ua).2)
    · exact .inl (e ▸ (R.rotate ub).2)

/-- The orientation and the starting neighbor chosen by Lemma 21. -/
def Rotation.oriented (R : B.Rotation inside) (rev : Bool) : B.Rotation inside :=
  if rev then R.flip else R

def Tour.oriented (R : B.Rotation inside) (T : B.Tour R.turn n c)
    (s : Nat) (hs : s < n) (rev : Bool) : B.Tour (R.oriented rev).turn n c :=
  match rev with
  | false => T.shift s hs
  | true => (T.shift s hs).flip R

theorem Tour.oriented_val (R : B.Rotation inside) (T : B.Tour R.turn n c)
    {s : Nat} (hs : s < n) (rev : Bool) (i : Nat) :
    (T.oriented R s hs rev).val i = T.val ((s + (if rev then n-i else i))%n) := by
  cases rev <;> simp [oriented, shift, flip, revIndex, Nat.add_mod_mod]

theorem Rotation.oriented_degree (R : B.Rotation inside) (rev : Bool) :
    (R.oriented rev).degree = R.degree := by cases rev <;> rfl

end Promotion.Graph
