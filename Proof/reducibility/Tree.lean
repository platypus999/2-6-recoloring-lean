import reducibility.PeelBuffers
import certificates.Bridges

namespace Recolor.Peel
open Recolor.Catalog

/-- Global inner vertex labels in each block. The extra list records the swaps
permitted at this node. The checker validates every swap before using it. -/
inductive Plan where
  | done
  | base (labels : List Nat) (allowed : List (Nat × Nat))
  | step (block : List Nat) (allowed : List (Nat × Nat)) (rest : Plan)
  deriving Repr

def Plan.V : Plan → Type
  | .done => Empty
  | .base labels _ => Fin labels.length
  | .step block _ rest => Fin block.length ⊕ rest.V

def Plan.decEq : (p : Plan) → DecidableEq p.V
  | .done => inferInstanceAs (DecidableEq Empty)
  | .base labels _ => inferInstanceAs (DecidableEq (Fin labels.length))
  | .step b _ r =>
    letI : DecidableEq r.V := r.decEq
    inferInstanceAs (DecidableEq (Fin b.length ⊕ r.V))

instance (p : Plan) : DecidableEq p.V := p.decEq

def Plan.vertices : (p : Plan) → List p.V
  | .done => []
  | .base labels _ => List.finRange labels.length
  | .step b _ r => (List.finRange b.length).map Sum.inl ++ r.vertices.map Sum.inr

theorem Plan.cover (p : Plan) (x : p.V) : x ∈ p.vertices := by
  induction p with
  | done => exact nomatch x
  | base _ _ => exact mem_finRange x
  | step b a r ih =>
    cases x with
    | inl t => exact List.mem_append_left _ (List.mem_map.mpr ⟨t,mem_finRange t,rfl⟩)
    | inr t => exact List.mem_append_right _ (List.mem_map.mpr ⟨t,ih t,rfl⟩)

def Plan.label : (p : Plan) → p.V → Nat
  | .done, v => nomatch v
  | .base labels _, v => labels.get v
  | .step b _ _, .inl i => b[i]
  | .step _ _ r, .inr v => r.label v

def Plan.permit (p : Plan) : Nat → Nat → Bool :=
  match p with
  | .done => fun _ _ => false
  | .base _ a => fun x y => a.contains (min x y,max x y)
  | .step _ a _ => fun x y => a.contains (min x y,max x y)

structure Input (R : Type) where
  edges : Nat → Nat → Bool
  outside : Nat → List R

def Input.edge {R} (D : Input R) (x y : Nat) : Bool :=
  x != y && (D.edges x y || D.edges y x)

theorem Input.edge_comm {R} (D : Input R) (x y : Nat) : D.edge x y = D.edge y x := by
  by_cases eq : x = y
  · subst y; rfl
  · have b1 : (x == y) = false := by simp [eq]
    have b2 : (y == x) = false := by simp [Ne.symm eq]
    simp [Input.edge,bne,b1,b2,Bool.or_comm]

theorem Input.irrefl {R} (D : Input R) (x : Nat) : D.edge x x = false := by simp [Input.edge]

def Input.patch {R} (D : Input R) (p : Plan) : Patch p.V R where
  inner := fun i j => D.edge (p.label i) (p.label j) = true
  cross := fun i r => r ∈ D.outside (p.label i)
  ring := fun _ _ => False

def Input.mark {R} (D : Input R) (p : Plan) (i j : p.V) : Bool :=
  D.edge (p.label i) (p.label j) && p.permit (p.label i) (p.label j)

namespace Input
variable {R : Type} [DecidableEq R] (D : Input R) (b : List Nat) (a : List (Nat × Nat)) (r : Plan)

private abbrev SumV := Fin b.length ⊕ r.V
private abbrev T := Plan.step b a r

def lowAdj (x y : Fin b.length) := D.edge b[x] b[y]
def higher (x : Fin b.length) : List (r.V ⊕ R) :=
  ((r.vertices.filter (fun y => D.edge b[x] (r.label y))).map Sum.inl) ++
    ((D.outside b[x]).map Sum.inr)

def board : Fiber.Board (fiber (D.patch (.step b a r))) where
  vertices := List.finRange b.length
  covers := mem_finRange
  adj := D.lowAdj b
  inner := by
    intro x y ed
    refine ⟨?_,ed⟩
    intro eq; subst y
    exact Bool.false_ne_true ((D.irrefl b[x]) ▸ ed)
  outside := D.higher b r
  cross := by
    intro x y h
    cases y with
    | inl y =>
      apply List.mem_append_left
      apply List.mem_map.mpr
      have ed : D.edge b[x] (r.label y) = true := h.elim id (by
        intro e; change D.edge (r.label y) b[x] = true at e; rwa [D.edge_comm] at e)
      exact ⟨y,List.mem_filter.mpr ⟨r.cover y,ed⟩,rfl⟩
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y,h,rfl⟩)

def lowNeighbors (x : Fin b.length) : List (Fin b.length ⊕ (r.V ⊕ R)) :=
  (((List.finRange b.length).filter (fun y => D.lowAdj b x y)).map Sum.inl) ++
    ((D.higher b r x).map Sum.inr)

def five (hs : ∀ x, (D.lowNeighbors b r x).length ≤ 5) : (fiber (D.patch (.step b a r))).FiveBound where
  vertices := List.finRange b.length
  covers := mem_finRange
  neighbors := D.lowNeighbors b r
  degree := hs
  contains := by
    intro x y hy
    cases y with
    | inl y =>
      apply List.mem_append_left
      apply List.mem_map.mpr
      have ed : D.lowAdj b x y = true := hy.elim id (fun e => (D.edge_comm b[x] b[y]).trans e)
      exact ⟨y,List.mem_filter.mpr ⟨mem_finRange y,ed⟩,rfl⟩
    | inr y => exact List.mem_append_right _ (List.mem_map.mpr ⟨y,(D.board b a r).cross x y hy,rfl⟩)
  loopless := by
    intro x he
    exact Bool.false_ne_true ((D.irrefl b[x]) ▸ he)

def checkNode : Bool :=
  let M := D.mark (Plan.step b a r)
  let N := D.mark r
  let B := D.board b a r
  let low := List.finRange b.length
  low.all (fun x => (D.lowNeighbors b r x).length ≤ 5) &&
    low.all (fun x => low.all (fun y => !D.lowAdj b x y || M (.inl x) (.inl y))) &&
    r.vertices.all (fun y => B.singleCheck (crossMark M) (.inl y)) &&
    r.vertices.all (fun y => r.vertices.all (fun z =>
      !N y z || (M (.inr y) (.inr z) && B.swapCheck (.inl y) (.inl z))))

def check (D : Input R) : Plan → Bool
  | .done => true
  | .base _ _ => false
  | .step b a r => D.checkNode b a r && check D r

theorem node_sound (ok : D.checkNode b a r = true) (ρ : R → Color)
    (rest : Root (D.patch r) (fun i j => D.mark r i j = true) ρ) :
    Root (D.patch (.step b a r)) (fun i j => D.mark (.step b a r) i j = true) ρ := by
  have node := ok
  simp only [checkNode, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at node
  obtain ⟨⟨⟨deg, internal⟩, single⟩, sw⟩ := node
  apply peel (D.five b a r (fun x => deg x (mem_finRange x)))
  · intro x y ed
    have here := internal x (mem_finRange x) y (mem_finRange y)
    change D.lowAdj b x y = true at ed
    simpa [ed] using here
  · apply lifts_of_boards _ (D.board b a r) (D.mark (.step b a r)) (D.mark r)
    · exact fun y => single y (r.cover y)
    · intro y z e
      simpa [e] using sw y (r.cover y) z (r.cover z)
  · exact rest

theorem sound (p : Plan) (ok : D.check p = true) (ρ : R → Color) :
    Root (D.patch p) (fun i j => D.mark p i j = true) ρ := by
  induction p with
  | done =>
    let e : Plan.done.V → Color := fun v => nomatch v
    refine ⟨e, ?_, ?_⟩
    · constructor <;> intro v <;> exact nomatch v
    intro z
    have eq : z = e := funext (fun v => nomatch v)
    rw [eq]; exact .nil _
  | step b a r ih =>
    change (checkNode D b a r && check D r) = true at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨node, tail⟩ := ok
    exact D.node_sound b a r node ρ (ih tail)
  | base b a => exact False.elim (Bool.false_ne_true ok)

def checkPrefix (D : Input R) : Plan → Bool
  | .step b a r => D.checkNode b a r && checkPrefix D r
  | _ => true

def terminal : Plan → Plan
  | .step _ _ r => terminal r
  | p => p

theorem prefix_sound (p : Plan) (ok : D.checkPrefix p = true) (ρ : R → Color)
    (last : Root (D.patch (terminal p)) (fun i j => D.mark (terminal p) i j = true) ρ) :
    Root (D.patch p) (fun i j => D.mark p i j = true) ρ := by
  induction p with
  | done => exact last
  | base _ _ => exact last
  | step b a r ih =>
    change (D.checkNode b a r && D.checkPrefix r) = true at ok
    rw [Bool.and_eq_true] at ok
    exact D.node_sound b a r ok.1 ρ (ih ok.2 last)

end Input
end Recolor.Peel
