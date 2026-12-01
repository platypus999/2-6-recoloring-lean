import reducibility.Semantics

/-! A finite certificate for list colorability. When a vertex has more colors
than neighbours, it can be colored last. Otherwise expose a color from one
vertex's list. For every possible set of vertices offering this color, paint an
independent subset with it and delete the color from the remaining lists. -/
namespace Recolor.ListGame

def prune (xs : List Color) : List Color → List Color
  | [] => xs
  | c :: cs => prune (xs.erase c) cs

theorem prune_length (xs ys : List Color) : xs.length ≤ (prune xs ys).length + ys.length := by
  induction ys generalizing xs with
  | nil => simp [prune]
  | cons y ys ih =>
    have h := ih (xs.erase y)
    have h' := List.le_length_erase (a := y) (l := xs)
    simp only [prune, List.length_cons]
    omega

theorem prune_nodup {xs : List Color} (h : xs.Nodup) (ys : List Color) :
    (prune xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih => exact ih (h.erase y)

theorem mem_prune {xs ys : List Color} (h : xs.Nodup) (a : Color) :
    a ∈ prune xs ys ↔ a ∈ xs ∧ a ∉ ys := by
  induction ys generalizing xs with
  | nil => simp [prune]
  | cons y ys ih =>
    rw [prune, ih (h.erase y), h.mem_erase_iff]
    simp only [List.mem_cons, not_or]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

theorem exists_mem_of_pos {xs : List Color} (h : 0 < xs.length) : ∃ a, a ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons v vs => exact ⟨v, by simp⟩

theorem fresh {xs ys : List Color} (h : xs.Nodup) (size : ys.length < xs.length) :
    ∃ c, c ∈ xs ∧ c ∉ ys := by
  have hlen := prune_length xs ys
  obtain ⟨c,hc⟩ := exists_mem_of_pos (xs := prune xs ys) (by omega)
  exact ⟨c, (mem_prune h c).mp hc⟩

variable {A : Type} [DecidableEq A]

def subsets : List A → List (List A)
  | [] => [[]]
  | x :: xs => let s := subsets xs; s.map (x :: ·) ++ s

theorem filter_mem_subsets (xs : List A) (p : A → Bool) :
    xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases e : p x <;> simp [subsets, List.filter_cons, e, ih]

theorem subset_of_mem_subsets {xs s : List A} (h : s ∈ subsets xs) :
    ∀ v ∈ s, v ∈ xs := by
  induction xs generalizing s with
  | nil => simp [subsets] at h; simp [h]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map] at h
    rcases h with ⟨t,ht,rfl⟩ | hs
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · simp
      · exact List.mem_cons_of_mem x (ih ht v hv)
    · exact fun v hv => List.mem_cons_of_mem x (ih hs v hv)

abbrev Adj (A : Type) := A → A → Bool
abbrev Lists (A : Type) := A → List Color

def neighbor (E : Adj A) (x y : A) := x != y && (E x y || E y x)
def neighbors (E : Adj A) (V : List A) (x : A) := V.filter (neighbor E x)

def properOn (E : Adj A) (V : List A) (L : Lists A) (a : A → Color) : Prop :=
  (∀ x ∈ V, a x ∈ L x) ∧ (∀ x ∈ V, ∀ y ∈ V, x ≠ y → E x y = true → a x ≠ a y)

def goodLists (V : List A) (k : A → Nat) (L : Lists A) : Prop :=
  ∀ x ∈ V, (L x).Nodup ∧ k x ≤ (L x).length

def chooses (E : Adj A) (V : List A) (k : A → Nat) : Prop :=
  ∀ L, goodLists V k L → ∃ a, properOn E V L a

def without (V : List A) (x : A) := V.filter (· != x)

theorem peel {E : Adj A} {V : List A} {k : A → Nat} {x : A}
    (hx : x ∈ V) (hs : (neighbors E V x).length < k x)
    (rest : chooses E (without V x) k) : chooses E V k := by
  intro L hL
  obtain ⟨a,ha,he⟩ := rest L (fun v hv => hL v (List.mem_filter.mp hv).1)
  let ban := (neighbors E V x).map a
  have hban : ban.length < (L x).length := by
    dsimp [ban]; rw [List.length_map]; exact Nat.lt_of_lt_of_le hs (hL x hx).2
  obtain ⟨c,hc,avoid⟩ := fresh (hL x hx).1 hban
  refine ⟨fun v => if v = x then c else a v, ?_, ?_⟩
  · intro v hv
    by_cases h : v = x
    · simpa [h] using hc
    · simpa [h] using ha v (by simp [without, hv, h])
  · intro u hu v hv ne e
    by_cases ux : u = x
    · subst u
      have vx := Ne.symm ne
      simp only [if_pos rfl, if_neg vx]
      intro eq
      apply avoid
      exact List.mem_map.mpr ⟨v, by simp [neighbors,neighbor,hv,ne,e], eq.symm⟩
    · by_cases vx : v = x
      · subst v
        simp only [if_neg ux, if_pos rfl]
        intro eq
        apply avoid
        exact List.mem_map.mpr ⟨u, by simp [neighbors,neighbor,hu,Ne.symm ne,e], eq⟩
      · simp only [if_neg ux, if_neg vx]
        exact he u (by simp [without,hu,ux]) v (by simp [without,hv,vx]) ne e

def independent (E : Adj A) (T : List A) : Bool :=
  T.all fun x => T.all fun y => !(neighbor E x y)

def removeSet (V T : List A) := V.filter (fun x => !T.contains x)
def remaining (k : A → Nat) (S : List A) (x : A) :=
  if x ∈ S then k x - 1 else k x

theorem paint {E : Adj A} {V : List A} {k : A → Nat} {x : A}
    (hx : x ∈ V) (pos : 0 < k x)
    (wins : ∀ S ∈ subsets V, x ∈ S → ∃ T ∈ subsets S, independent E T = true ∧
      chooses E (removeSet V T) (remaining k S)) : chooses E V k := by
  intro L hL
  obtain ⟨c,hc⟩ := exists_mem_of_pos (Nat.lt_of_lt_of_le pos (hL x hx).2)
  let S := V.filter (fun u => (L u).contains c)
  have xS : x ∈ S := by simp [S,hx,hc]
  obtain ⟨T,ht,ind,child⟩ := wins S (filter_mem_subsets _ _) xS
  have sub := subset_of_mem_subsets ht
  let L' : Lists A := fun v => (L v).erase c
  obtain ⟨a,ha,he⟩ := child L' (by
    intro v hv
    have hV := (List.mem_filter.mp hv).1
    have hvL := hL v hV
    refine ⟨hvL.1.erase c, ?_⟩
    by_cases mem : v ∈ S
    · have i := List.le_length_erase (a:=c) (l:=L v)
      simp only [remaining,if_pos mem]; dsimp [L']; omega
    · have absent : c ∉ L v := by simpa [S,hV] using mem
      simpa [L',remaining,mem,List.erase_of_not_mem absent] using hvL.2)
  let b := fun v => if v ∈ T then c else a v
  refine ⟨b, ?_, ?_⟩
  · intro v hv
    by_cases vt : v ∈ T
    · have vs := sub v vt
      simpa [b,vt,S,hv] using vs
    · have hl := ha v (by simp [removeSet,hv,vt])
      simpa [b,vt] using List.mem_of_mem_erase hl
  · intro u hu v hv ne edge
    by_cases ut : u ∈ T
    · by_cases vt : v ∈ T
      · have bad := List.all_eq_true.mp (List.all_eq_true.mp ind u ut) v vt
        simp [neighbor,ne,edge] at bad
      · have av := ha v (by simp [removeSet,hv,vt])
        have diff := ((hL v hv).1.mem_erase_iff.mp av).1
        simpa [b,ut,vt] using Ne.symm diff
    · by_cases vt : v ∈ T
      · have au := ha u (by simp [removeSet,hu,ut])
        have diff := ((hL u hu).1.mem_erase_iff.mp au).1
        simpa [b,ut,vt] using diff
      · simpa [b,ut,vt] using he u (by simp [removeSet,hu,ut]) v (by simp [removeSet,hv,vt]) ne edge

def check (E : Adj A) : Nat → List A → (A → Nat) → Bool
  | 0, V, _ => V.isEmpty
  | n+1, V, k => match V with
    | [] => true
    | x :: xs =>
      match V.find? (fun u => (neighbors E V u).length < k u) with
      | some u => check E n (without V u) k
      | none => 0 < k x && (subsets (x::xs)).all fun S =>
        !S.contains x || (subsets S).any fun T =>
          !T.isEmpty && independent E T && check E n (removeSet V T) (remaining k S)

theorem check_sound {E : Adj A} {n : Nat} {V : List A} {k : A → Nat}
    (ok : check E n V k = true) : chooses E V k := by
  induction n generalizing V k with
  | zero =>
    cases V with
    | nil => exact fun _ _ => ⟨fun _ => 0, by simp [properOn]⟩
    | cons _ _ => simp [check] at ok
  | succ n ih =>
    cases V with
    | nil => exact fun _ _ => ⟨fun _ => 0, by simp [properOn]⟩
    | cons x xs =>
      let V := x :: xs
      change check E (n+1) V k = true at ok
      dsimp only [V, check] at ok
      split at ok <;> rename_i h
      · have hd := List.find?_some h
        simp only [decide_eq_true_eq] at hd
        exact peel (List.mem_of_find?_eq_some h) hd (ih ok)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        obtain ⟨pos,hall⟩ := ok
        apply paint (x := x) (by simp) pos
        intro S hS hx
        have hs := List.all_eq_true.mp hall S hS
        simp [hx] at hs
        obtain ⟨t,tm,⟨_,ind⟩,win⟩ := hs
        exact ⟨t,tm,ind,ih win⟩

end Recolor.ListGame
