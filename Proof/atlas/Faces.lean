import atlas.All
import Region

namespace Recolor.Catalog
open Promotion Promotion.Graph

abbrev Triangle := Nat × Nat × Nat

/-- The triangular faces introduced by filling the outer fan in Definition 16. -/
def fanFaces (d : Drawing) (v desired : Nat) : List Triangle :=
  if desired = 0 then [] else
  let bs := d.boundary
  let j := bs.idxOf v
  let a := bs[(j+bs.length-1)%bs.length]?.getD 0
  let b := bs[(j+1)%bs.length]?.getD 0
  let next := (expand d v desired).next
  let fresh := (List.range (next-d.next)).map (d.next + ·)
  List.zipWith (fun x y => (v,x,y)) (a :: fresh) (fresh ++ [b])

def boundedFaces (spec : Nat × List Nat) : List Triangle :=
  let n := spec.1
  let start := (List.range n).map fun i => (0,i+1,(i+1)%n+1)
  ((List.range n).foldl (fun (s : Drawing × List Triangle) i =>
      let m := spec.2[i]?.getD 0
      (expand s.1 (i+1) m, s.2 ++ fanFaces s.1 (i+1) m)) (wheel n, start)).2

def tag (s : Nat × List Nat) (p : Nat) : Key :=
  ((nameTable[Discharging.catalog.idxOf s]?.getD [])[p]?).getD .hub

def cyclic {α : Type} (a b c x y z : α) : Prop :=
  (a=x ∧ b=y ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨ (a=z ∧ b=x ∧ c=y)

def faceChart (s : Nat × List Nat) (p : Triangle) : Prop :=
  ∃ t : Chart s.1, ∃ j : Fin (size s.1 s.2 t),
    cyclic (tag s p.1) (tag s p.2.1) (tag s p.2.2)
      (anchor t) (slot s.2 t j) (slot s.2 t (succ (size s.1 s.2 t) j))

instance faceChartDec (s : Nat × List Nat) (p : Triangle) : Decidable (faceChart s p) := by
  unfold faceChart cyclic
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem faceTables : Discharging.catalog.all (fun s =>
    (boundedFaces s).all (fun p => decide (faceChart s p))) = true := by decide +kernel

variable {V : Type} {B : Graph V} {inside five : V → Prop}

def Face (R : B.Rotation inside) (a b c : V) : Prop := B.adj a b ∧ R.turn a b = c

theorem Face.rotate {R : B.Rotation inside} {a b c : V} (h : Face R a b c) : Face R b c a := by
  rcases h with ⟨e, rfl⟩
  exact ⟨R.triEdge e, (R.rotate e).1⟩

/-- Definition 14 in the finite presentation: bounded faces map to faces,
the image induces precisely the given edges, and the inner stars are full. -/
structure Strong (s : Nat × List Nat) (R : B.Rotation inside) (f : (build s).V → V) : Prop where
  injective : ∀ {x y}, f x = f y → x = y
  induced : ∀ x y, B.adj (f x) (f y) ↔ (build s).graph.adj x y
  full : ∀ x, (atlas s).inner x = true → ∀ w, B.adj (f x) w ↔
    ∃ y, (build s).graph.adj x y ∧ f y = w
  faces : ∀ x y z, (x.val,y.val,z.val) ∈ boundedFaces s → Face R (f x) (f y) (f z)

theorem strong_of_match (s : Nat × List Nat) (hs : s ∈ Discharging.catalog)
    (R : B.Rotation inside) {c : V} (H : B.Tour R.turn s.1 c)
    (matched : (atlas s).Matched R H (five := five)) {region : V → Prop}
    (closed : ∀ w, inside w → ∀ v, B.Close w v → region v)
    (fill : (B.inducedOn region).Filled (fun w => inside w.val) (fun w => five w.val)) :
    Strong s R ((atlas s).image R H) := by
  let K := atlas s
  have ok := allAtlases s hs
  have D := K.development R H ok matched
  have full := D.inducedIn closed fill
  refine ⟨full.1, full.2, fun x ix => K.fullStars R H ok matched ix, ?_⟩
  intro x y z membership
  obtain ⟨t,j,ord⟩ := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp faceTables s hs) (x.val,y.val,z.val) membership)
  have ht := Nat.zero_lt_of_lt j.isLt
  obtain ⟨a,b,ha,hb,_⟩ := ok.fullChart t j
  obtain ⟨_,e,_,he,_⟩ := ok.fullChart t ⟨_,succ_lt ht j⟩
  have tri : Face R (K.image R H a) (K.image R H b) (K.image R H e) :=
    K.face R H ok matched t j ha hb he
  change cyclic (K.code x) (K.code y) (K.code z) (anchor t) (K.entry t j)
    (K.entry t (succ (K.length t) j)) at ord
  change K.code e = K.entry t (succ (K.length t) j) at he
  rcases ord with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · rw [ok.injective _ _ (u.trans ha.symm), ok.injective _ _ (v.trans hb.symm),
      ok.injective _ _ (w.trans he.symm)]
    exact tri
  · rw [ok.injective _ _ (u.trans hb.symm), ok.injective _ _ (v.trans he.symm),
      ok.injective _ _ (w.trans ha.symm)]
    exact tri.rotate
  · rw [ok.injective _ _ (u.trans he.symm), ok.injective _ _ (v.trans ha.symm),
      ok.injective _ _ (w.trans hb.symm)]
    exact tri.rotate.rotate

end Recolor.Catalog
