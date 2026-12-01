import ambient.Rotation
import FourColor.Discharge

open FourColor Equiv Equiv.Perm
namespace Recolor.Triangulate
open Separation

/-- The three oriented darts of each of the three triangles attached to one
    oriented side of the old face. -/
inductive Tag | a | b | c | d | e | f | g | h | i deriving DecidableEq
open Tag
instance : Fintype Tag := ⟨{a,b,c,d,e,f,g,h,i}, fun x => by cases x <;> decide⟩
@[simp] theorem card_tag : Fintype.card Tag = 9 := rfl
variable {D : Type} (G : Hypermap D) (hp : G.Plain)
abbrev TD (D : Type) := Tag × D

def flip : TD D → TD D
  | (.a,x) => (.a,G.edge x)
  | (.b,x) => (.f,x)
  | (.c,x) => (.d,G.node x)
  | (.d,x) => (.c,G.node⁻¹ x)
  | (.e,x) => (.g,x)
  | (.f,x) => (.b,x)
  | (.g,x) => (.e,x)
  | (.h,x) => (.i,G.node⁻¹ x)
  | (.i,x) => (.h,G.node x)

def cycle : TD D → TD D
  | (.a,x) => (.b,x) | (.b,x) => (.c,x) | (.c,x) => (.a,x)
  | (.d,x) => (.e,x) | (.e,x) => (.f,x) | (.f,x) => (.d,x)
  | (.g,x) => (.h,x) | (.h,x) => (.i,x) | (.i,x) => (.g,x)

include hp in
theorem inv_flip (x : TD D) : flip G (flip G x) = x := by
  rcases x with ⟨t,x⟩; cases t <;> simp [flip,hp.edge_edge]

def E : Perm (TD D) := Function.Involutive.toPerm _ (inv_flip G hp)

def N : Perm (TD D) where
  toFun := cycle
  invFun x := cycle (cycle x)
  left_inv := by rintro ⟨t,x⟩; cases t <;> rfl
  right_inv := by rintro ⟨t,x⟩; cases t <;> rfl

def map : Hypermap (TD D) where
  edge := E G hp
  node := N
  face := N⁻¹ * E G hp
  node_face_edge := by apply Equiv.ext; intro x; change N (N⁻¹ (flip G (flip G x))) = x; rw [inv_flip G hp]; simp

@[simp] theorem edge_apply (x : TD D) : (map G hp).edge x = flip G x := rfl
@[simp] theorem node_apply (x : TD D) : (map G hp).node x = cycle x := rfl
@[simp] theorem face_apply (x : TD D) : (map G hp).face x = cycle (cycle (flip G x)) := rfl

theorem plain : (map G hp).Plain :=
  ⟨inv_flip G hp, by rintro ⟨t,x⟩; cases t <;> simp [flip,hp.edge_ne]⟩
theorem cubic : (map G hp).Cubic := ⟨by rintro ⟨t,x⟩ _; cases t <;> rfl,
  by rintro ⟨t,x⟩ _; cases t <;> simp [cycle]⟩

abbrev Face := Quotient (SameCycle.setoid G.node)
abbrev index := Vertex G ⊕ D ⊕ Face G

def name : TD D → index G
  | (.a,x) | (.f,x) => .inl (vertex G (G.edge x))
  | (.c,x) => .inl (vertex G x)
  | (.b,x) | (.e,x) | (.i,x) => .inr (.inl x)
  | (.d,x) | (.g,x) => .inr (.inl (G.node⁻¹ x))
  | (.h,x) => .inr (.inr (Quotient.mk _ x))

theorem name_face (x : TD D) : name G ((map G hp).face x) = name G x := by
  have q (x : D) : vertex G (G.edge (G.node x)) = vertex G x := Quotient.sound (G.cface_edge_node x)
  have n (x : D) : (Quotient.mk (SameCycle.setoid G.node) (G.node⁻¹ x)) = Quotient.mk _ x :=
    Quotient.sound ⟨1, by simp⟩
  rcases x with ⟨t,x⟩; cases t <;> simp [flip,cycle,name,q] <;> exact n x

variable [Finite D]
def code : Vertex (map G hp) → index G := Quotient.lift (name G) (by
  intro x y h
  replace h := (sameCycle_iff_reflTransGen (map G hp).face x y).mp h
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih => rw [ih,hbc,name_face G hp])

private theorem qstep (x : TD D) : vertex (map G hp) ((map G hp).face x) = vertex (map G hp) x :=
  Quotient.sound ((map G hp).cface_face x).symm

private theorem cstep (x : D) : vertex (map G hp) (.c,G.face x) = vertex (map G hp) (.c,x) := by
  let y := G.face x
  have h1 := qstep G hp (.c,y)
  have h2 := qstep G hp (.f,G.node y)
  have h3 := qstep G hp (.a,G.node y)
  change vertex (map G hp) (.f,G.node y) = _ at h1
  change vertex (map G hp) (.a,G.node y) = _ at h2
  change vertex (map G hp) (.c,G.edge (G.node (G.face x))) = _ at h3
  rw [G.faceK] at h3
  exact (h3.trans (h2.trans h1)).symm

def old : Vertex G → Vertex (map G hp) := Quotient.lift (fun x => vertex _ (.c,x)) (by
  intro x y h
  replace h := (sameCycle_iff_reflTransGen G.face x y).mp h
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih => rw [ih,hbc,cstep])

def center : Face G → Vertex (map G hp) := Quotient.lift (fun x => vertex _ (.h,x)) (by
  intro x y hh
  replace hh := (sameCycle_iff_reflTransGen G.node x y).mp hh
  induction hh with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [ih,hbc]
    have z := qstep G hp (.h,G.node b)
    simpa [flip,cycle] using z)

def decode : index G → Vertex (map G hp) := Sum.elim (old G hp) (Sum.elim (fun x => vertex _ (.b,x)) (center G hp))

theorem decode_code : Function.LeftInverse (decode G hp) (code G hp) := by
  intro v; refine Quotient.inductionOn v (fun x => ?_)
  obtain ⟨t,x⟩ := x
  let Q (s : Tag) (y : D) := vertex (map G hp) (s,y)
  have ac (y : D) : Q .c (G.edge y) = Q .a y := qstep G hp (.a,y)
  have ef (y : D) : Q .e y = Q .b y := qstep G hp (.b,y)
  have ie (y : D) : Q .i y = Q .e y := qstep G hp (.e,y)
  have fa (y : D) : Q .a y = Q .f y := qstep G hp (.f,y)
  have bg (y : D) : Q .b (G.node⁻¹ y) = Q .d y := qstep G hp (.d,y)
  have dg (y : D) : Q .d y = Q .g y := qstep G hp (.g,y)
  cases t
  · exact ac x
  · rfl
  · rfl
  · exact bg x
  · exact (ef x).symm
  · exact (ac x).trans (fa x)
  · exact (bg x).trans (dg x)
  · rfl
  · exact ((ie x).trans (ef x)).symm

def vertexEquiv : Vertex (map G hp) ≃ index G where
  toFun := code G hp
  invFun := decode G hp
  left_inv := decode_code G hp
  right_inv := by
    rintro (v|x|f)
    · exact Quotient.inductionOn v fun _ => rfl
    · rfl
    · exact Quotient.inductionOn f fun _ => rfl

end Recolor.Triangulate
