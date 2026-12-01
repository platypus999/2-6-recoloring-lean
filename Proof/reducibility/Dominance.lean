import reducibility.TerminalRows

namespace Recolor.Orbits
open Recolor.Catalog

/-- Two packed permutations direct the weak color names to and from the
representative. The six inverse equations validate both directions. -/
def slot (p : Nat) (c : Color) : Color := ⟨((p >>> (3*c.val)) % 8) % 6, Nat.mod_lt _ (by decide)⟩

def keyCode (k : Key) : Nat := k.foldl (fun n d => 128*n+d) 0

def sortedRows (ks : List Key) : List Key := Reflect.sort (fun l r => keyCode l ≤ keyCode r) ks

def ticket (packed : Array Nat) (i : Nat) : Nat :=
  (packed[i / 16]?.getD 0 >>> ((i % 16)*48)) % 2^48

def repIndex (t : Nat) := t >>> 36
def srcPerm (t : Nat) := t % 2^18
def revPerm (t : Nat) := (t >>> 18) % 2^18

def checkPair (k rep : Key) (t : Nat) : Bool :=
  (List.finRange 6).all fun c =>
    slot (revPerm t) (slot (srcPerm t) c) == c &&
    slot (srcPerm t) (slot (revPerm t) c) == c &&
    ((col k c &&& col rep (slot (srcPerm t) c)) == col k c)

def auditRows (rows reps bad : List Key) (packed : Array Nat) : Bool :=
  let table := reps.toArray
  (sortedRows rows).zipIdx.all fun (k,i) =>
    let t := ticket packed i
    match table[repIndex t]? with
    | none => bad.contains k
    | some rep => checkPair k rep t

def Dominated (k rep : Key) : Prop :=
  ∃ μ : PalettePermutation, ∀ c i, (col k c).testBit i = true → (col rep (μ.toFun c)).testBit i = true

theorem checkPair_sound {k rep : Key} {t : Nat} (h : checkPair k rep t = true) : Dominated k rep := by
  simp only [checkPair,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  let p : PalettePermutation := ⟨slot (srcPerm t),slot (revPerm t),
    fun c => (h c (mem_finRange c)).1.1, fun c => (h c (mem_finRange c)).1.2⟩
  refine ⟨p,?_⟩
  intro c i hi
  have he := congrArg (fun n : Nat => n.testBit i) (h c (mem_finRange c)).2
  simpa [Nat.testBit_and,hi,p] using he

theorem auditRows_sound {rows reps bad : List Key} {packed : Array Nat}
    (h : auditRows rows reps bad packed = true) {k : Key} (hk : k ∈ rows) :
    k ∈ bad ∨ ∃ t ∈ reps, Dominated k t := by
  have sorted : k ∈ sortedRows rows := (Reflect.sort_perm _ rows).mem_iff.mpr hk
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp sorted
  have tagged : (k,i) ∈ (sortedRows rows).zipIdx := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i, by simpa using hi, by simp [eq]⟩
  have row := List.all_eq_true.mp h (k,i) tagged
  dsimp only at row
  cases found : reps.toArray[repIndex (ticket packed i)]? with
  | none =>
    rw [found] at row
    exact Or.inl (List.contains_iff_mem.mp row)
  | some rep =>
    rw [found] at row
    right
    refine ⟨rep, ?_, checkPair_sound row⟩
    obtain ⟨idx,he⟩ := Array.getElem?_eq_some_iff.mp found
    exact List.mem_iff_getElem.mpr ⟨_,by simpa using idx,by simpa using he⟩

end Recolor.Orbits
