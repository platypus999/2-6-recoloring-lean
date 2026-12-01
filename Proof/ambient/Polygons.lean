import ambient.Fill
import Mathlib.Tactic.FinCases

namespace Recolor.Separation
open Promotion Promotion.Graph
variable {V : Type} {B : Graph V} (F : Family B) (turn : V → V → V)

def rimEdge {n : Nat} (i j : Fin n) : Prop :=
  (i.val+1)%n = j.val ∨ (j.val+1)%n = i.val

/-- The only topological input for each nonfacial chordless short cycle. -/
def BuildsShort : Prop := ∀ (vs : List V) (hr : 3 ≤ vs.length ∧ vs.length ≤ 5), vs.Nodup →
  (∀ i : Fin vs.length, B.adj (vs.get i) (vs.get ⟨(i.val+1)%vs.length,Nat.mod_lt _ (by omega)⟩)) →
  (∀ i j : Fin vs.length, B.adj (vs.get i) (vs.get j) → rimEdge i j) →
  (∀ u ∈ vs, ∀ v ∈ vs, B.adj u v → turn u v ∉ vs) →
  ∃ C, F.accepts C ∧ C.ring = vs

def TurnRules : Prop := ∀ {u v}, B.adj u v →
  B.adj v (turn u v) ∧ turn v (turn u v) = u ∧ turn (turn u v) u = v

private theorem turn_other (rules : TurnRules (B := B) turn) {a b} (ab : B.adj a b) :
    B.adj a (turn a b) := by
  have h := (rules (rules ab).1).1
  rw [(rules ab).2.1] at h
  exact B.sym h

private theorem noFace (rules : TurnRules (B := B) turn) (vs : List V)
    (chord : ∀ i j : Fin vs.length, B.adj (vs.get i) (vs.get j) → rimEdge i j)
    (triples : ∀ i j k : Fin vs.length, rimEdge i j → rimEdge i k → ¬rimEdge j k) :
    ∀ u ∈ vs, ∀ v ∈ vs, B.adj u v → turn u v ∉ vs := by
  intro u hu v hv e ht
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hu
  obtain ⟨j,hj,ej⟩ := List.getElem_of_mem hv
  obtain ⟨k,hk,ek⟩ := List.getElem_of_mem ht
  let ii : Fin vs.length := ⟨i,hi⟩
  let jj : Fin vs.length := ⟨j,hj⟩
  let kk : Fin vs.length := ⟨k,hk⟩
  change vs.get ii = u at ei
  change vs.get jj = v at ej
  change vs.get kk = turn u v at ek
  apply triples ii jj kk
  · apply chord ii jj; rw [ei,ej]; exact e
  · apply chord ii kk; rw [ei,ek]; exact turn_other turn rules e
  · apply chord jj kk; rw [ej,ek]; exact (rules e).1

private theorem triple4 : ∀ i j k : Fin 4, rimEdge i j → rimEdge i k → ¬rimEdge j k := by
  unfold rimEdge; decide
private theorem triple5 : ∀ i j k : Fin 5, rimEdge i j → rimEdge i k → ¬rimEdge j k := by
  unfold rimEdge; decide

private theorem adj_ne {x y} (e : B.adj x y) : x ≠ y := fun eq => B.irr _ (eq ▸ e)

private theorem sub_not_close {P : V → Prop} {x y : {v // P v}}
    (h : ¬ (B.inducedOn P).Close x y) : ¬ B.Close x.val y.val :=
  fun e => h (e.elim (fun eq => .inl (Subtype.ext eq)) Or.inr)

theorem square_cut (mk : BuildsShort F turn) (rules : TurnRules (B := B) turn)
    {a b c d : V} (ab : B.adj a b) (bc : B.adj b c) (cd : B.adj c d) (da : B.adj d a)
    (ac : ¬B.Close a c) (bd : ¬B.Close b d) : ∃ C, F.accepts C ∧ C.ring = [a,b,c,d] := by
  have nodup : [a,b,c,d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
    grind [adj_ne, Graph.Close]
  have edges (i : Fin 4) : B.adj ([a,b,c,d].get i)
      ([a,b,c,d].get ⟨(i.val+1)%4,Nat.mod_lt _ (by decide : 0<4)⟩) := by
    fin_cases i <;> assumption
  have chord (i j : Fin 4) (e : B.adj ([a,b,c,d].get i) ([a,b,c,d].get j)) : rimEdge i j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact False.elim (B.irr _ e)
      | exact False.elim (ac (.inr e))
      | exact False.elim (bd (.inr e))
      | exact False.elim (ac (.inr (B.sym e)))
      | exact False.elim (bd (.inr (B.sym e)))
  exact mk _ (by simp) nodup edges chord (noFace turn rules _ chord triple4)

theorem pentagon_cut (mk : BuildsShort F turn) (rules : TurnRules (B := B) turn)
    {a b c d e : V} (ab : B.adj a b) (bc : B.adj b c) (cd : B.adj c d)
    (de : B.adj d e) (ea : B.adj e a) (ac : ¬B.Close a c) (bd : ¬B.Close b d)
    (ce : ¬B.Close c e) (da : ¬B.Close d a) (eb : ¬B.Close e b) :
    ∃ C, F.accepts C ∧ C.ring = [a,b,c,d,e] := by
  have nodup : [a,b,c,d,e].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
    grind [adj_ne, Graph.Close]
  have edges (i : Fin 5) : B.adj ([a,b,c,d,e].get i)
      ([a,b,c,d,e].get ⟨(i.val+1)%5,Nat.mod_lt _ (by decide : 0<5)⟩) := by
    fin_cases i <;> assumption
  have chord (i j : Fin 5) (h : B.adj ([a,b,c,d,e].get i) ([a,b,c,d,e].get j)) : rimEdge i j := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact False.elim (B.irr _ h)
      | exact False.elim (ac (.inr h))
      | exact False.elim (bd (.inr h))
      | exact False.elim (ce (.inr h))
      | exact False.elim (da (.inr h))
      | exact False.elim (eb (.inr h))
      | exact False.elim (ac (.inr (B.sym h)))
      | exact False.elim (bd (.inr (B.sym h)))
      | exact False.elim (ce (.inr (B.sym h)))
      | exact False.elim (da (.inr (B.sym h)))
      | exact False.elim (eb (.inr (B.sym h)))
  exact mk _ (by simp) nodup edges chord (noFace turn rules _ chord triple5)

theorem triangle_cut (mk : BuildsShort F turn) (rules : TurnRules (B := B) turn)
    {a b c : V} (ab : B.adj a b) (ac : B.adj a c) (bc : B.adj b c)
    (notFace : ¬ (turn a b = c ∨ turn a c = b)) : ∃ C, F.accepts C ∧ C.ring = [a,b,c] := by
  have nodup : [a,b,c].Nodup := by simp [adj_ne ab, adj_ne ac, adj_ne bc]
  have edges (i : Fin 3) : B.adj ([a,b,c].get i)
      ([a,b,c].get ⟨(i.val+1)%3,Nat.mod_lt _ (by decide : 0<3)⟩) := by
    fin_cases i <;> first | exact ab | exact bc | exact B.sym ac
  have chord (i j : Fin 3) (e : B.adj ([a,b,c].get i) ([a,b,c].get j)) : rimEdge i j := by
    fin_cases i <;> fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (B.irr _ e)
  apply mk _ (by simp) nodup edges chord
  intro u hu v hv uv mem
  have uz := adj_ne (turn_other turn rules uv)
  have vz := adj_ne (rules uv).1
  have unv := adj_ne uv
  have first := (rules uv).2.1
  have second := (rules uv).2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv mem
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases mem with h | h | h <;> grind

theorem choice_facial [Finite V] (mk : BuildsShort F turn) (rules : TurnRules (B := B) turn)
    (L : Choice F) {u a b : V} (i : L.inside u) (ua : B.adj u a) (ub : B.adj u b)
    (ab : B.adj a b) : turn u a = b ∨ turn u b = a := by
  by_contra bad
  obtain ⟨C,rc,eq⟩ := triangle_cut F turn mk rules ua ub ab bad
  have ru := L.closed u i u (.inl rfl)
  have ra := L.closed u i a (.inr ua)
  have rb := L.closed u i b (.inr ub)
  exact L.prohibit_short C rc (by rw [eq]; simpa using And.intro ru (And.intro ra rb))
    ⟨u, by simp [eq], i⟩ (by simp [eq])

theorem choice_filled [Finite V] (mk : BuildsShort F turn) (rules : TurnRules (B := B) turn)
    (minDeg : ∀ v, 5 ≤ (neighbors B v).ncard) (L : Choice F) :
    (B.inducedOn L.region).Filled (fun w => L.inside w.val) (fun w => L.five w.val) := by
  constructor
  · intro a b c d ib ab bc cd da
    by_contra! bad
    obtain ⟨C, rc, eq⟩ := square_cut F turn mk rules ab bc cd da (sub_not_close bad.1) (sub_not_close bad.2)
    exact L.prohibit_short C rc (by rw [eq]; simp [a.property, b.property, c.property, d.property])
      ⟨b.val, by simp [eq], ib⟩ (by simp [eq])
  · intro a b c d e ic ab bc cd de ea ac bd ce da eb
    obtain ⟨C, rc, eq⟩ := pentagon_cut F turn mk rules ab bc cd de ea
      (sub_not_close ac) (sub_not_close bd) (sub_not_close ce) (sub_not_close da) (sub_not_close eb)
    obtain ⟨v, hv, edges⟩ := L.singleton_pentagon minDeg C rc
      (by rw [eq]; simp [a.property, b.property, c.property, d.property, e.property])
      ⟨c.val, by simp [eq], ic⟩ (by simp [eq])
    exact ⟨⟨v, L.closed v hv.1 v (.inl rfl)⟩, hv, edges _ (by simp [eq]), edges _ (by simp [eq]),
      edges _ (by simp [eq]), edges _ (by simp [eq]), edges _ (by simp [eq])⟩

end Recolor.Separation
