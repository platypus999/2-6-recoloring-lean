import Std

/-! The short-cycle argument in Appendix C.3. An induced four-cycle through
the interior is forbidden. An induced five-cycle has a common neighbor of
marked degree five. Starting with the local stars of the chosen inner
vertices, these two facts force the whole configuration to be induced. -/
namespace Promotion

structure Graph (V : Type) where
  adj : V → V → Prop
  sym : ∀ {u v}, adj u v → adj v u
  irr : ∀ u, ¬ adj u u

namespace Graph
variable {V W : Type} (A : Graph V) (B : Graph W)

/-- Equal or adjacent vertices. Using this relation allows walks to have
length less than four and treats all possible identifications explicitly. -/
def Close (u v : V) : Prop := u = v ∨ A.adj u v

theorem flip {u v} (h : A.Close u v) : A.Close v u :=
  h.elim (fun e => .inl e.symm) (fun e => .inr (A.sym e))

theorem edge_of_no_chord {a b c} (ab : A.Close a b) (bc : A.Close b c)
    (ac : ¬ A.Close a c) : A.adj a b :=
  ab.elim (fun h => False.elim (ac (h ▸ bc))) id

/-- Combinatorial consequences of the absence of smaller bad cycles in a
disk. The vertex predicate singles out vertices strictly inside the disk.
The fifth vertex axiom requires the actual (unmodified) degree-five witness. -/
structure Filled (interior five : V → Prop) : Prop where
  square : ∀ a b c d, interior b → A.adj a b → A.adj b c → A.adj c d → A.adj d a →
    A.Close a c ∨ A.Close b d
  pentagon : ∀ a b c d e, interior c →
    A.adj a b → A.adj b c → A.adj c d → A.adj d e → A.adj e a →
    ¬ A.Close a c → ¬ A.Close b d → ¬ A.Close c e → ¬ A.Close d a → ¬ A.Close e b →
    ∃ w, five w ∧ A.adj w a ∧ A.adj w b ∧ A.adj w c ∧ A.adj w d ∧ A.adj w e

theorem Filled.squareClose {inside five : V → Prop} (h : A.Filled inside five)
    {a b c d} (i : inside b) (ab : A.Close a b) (bc : A.Close b c)
    (cd : A.Close c d) (da : A.Close d a) : A.Close a c ∨ A.Close b d := by
  rcases ab with rfl | ab
  · exact .inl bc
  rcases bc with rfl | bc
  · exact .inl (.inr ab)
  rcases cd with rfl | cd
  · exact .inr (.inr bc)
  rcases da with rfl | da
  · exact .inl (.inr (A.sym cd))
  exact h.square _ _ _ _ i ab bc cd da

/-- A map obtained by developing the wheel and the selected adjacent stars.
Both the patch graph and the host graph are simple. -/
structure Development (f : V → W) (inner : V → Prop) (interior five : W → Prop)
    (center : V) : Prop where
  hom : ∀ {u v}, A.adj u v → B.adj (f u) (f v)
  center_inner : inner center
  inside : ∀ {x}, inner x → interior (f x)
  /-- Every abstract vertex lies on a spoke of length at most two. -/
  spoke : ∀ u, ∃ x, inner x ∧ A.Close u x ∧ A.Close x center
  /-- The image of the closed star at an inner vertex has the same local
  adjacency and equality relations. Triangle faciality supplies adjacency. -/
  link : ∀ {x u v}, inner x → A.Close u x → A.Close x v →
    B.Close (f u) (f v) → A.Close u v
  /-- All neighbors of the center occur on the abstract wheel. -/
  star : ∀ {w}, B.adj (f center) w → ∃ v, A.adj center v ∧ f v = w
  /-- Lemma 21, condition 2, in graph language. A blank between two selected
  immediate neighbors of the center cannot carry the degree-five label. -/
  blank : ∀ {w x y}, A.adj center w → ¬ inner w →
    inner x → inner y → x ≠ center → y ≠ center → x ≠ y →
    A.adj center x → A.adj center y → A.adj w x → A.adj w y → ¬ five (f w)

namespace Development
variable {A B} {f : V → W} {inner : V → Prop} {inside five : W → Prop} {c : V}
variable (D : A.Development B f inner inside five c) (F : B.Filled inside five)

include D in
theorem mapClose {u v} (e : A.Close u v) : B.Close (f u) (f v) :=
  e.elim (fun eq => .inl (congrArg f eq)) (fun h => .inr (D.hom h))

include D F in
theorem three {p x y q} (ix : inner x) (iy : inner y) (px : A.Close p x)
    (xy : A.Close x y) (yq : A.Close y q) (pq : B.Close (f p) (f q)) : A.Close p q := by
  rcases F.squareClose B (D.inside ix) (D.mapClose px) (D.mapClose xy)
      (D.mapClose yq) (B.flip pq) with py | xq
  · exact D.link iy (D.link ix px xy py) yq pq
  · exact D.link ix px (D.link iy xy yq xq) pq

theorem edge_of_reflected {p q} (e : A.Close p q) (h : B.adj (f p) (f q)) : A.adj p q :=
  e.elim (fun eq => False.elim (B.irr _ (eq ▸ h))) id

include D F in
/-- Pull back an edge or identification whose endpoints are connected through
the central star by a walk of length at most four. -/
theorem four {p x y q} (ix : inner x) (iy : inner y) (px : A.Close p x)
    (xc : A.Close x c) (cy : A.Close c y) (yq : A.Close y q)
    (pq : B.Close (f p) (f q)) : A.Close p q := by
  classical
  have ic := D.center_inner
  have pcx := D.mapClose px
  have xcc := D.mapClose xc
  have ccy := D.mapClose cy
  have ycq := D.mapClose yq
  by_cases pc : B.Close (f p) (f c)
  · exact D.three F ic iy (D.link ix px xc pc) cy yq pq
  by_cases xy : B.Close (f x) (f y)
  · exact D.three F ix iy px (D.link ic xc cy xy) yq pq
  by_cases cq : B.Close (f c) (f q)
  · exact D.three F ix ic px xc (D.link iy cy yq cq) pq
  by_cases yp : B.Close (f y) (f p)
  · exact D.link iy (D.three F ix ic px xc cy (B.flip yp)) yq pq
  by_cases qx : B.Close (f q) (f x)
  · exact D.link ix px (D.three F ic iy xc cy yq (B.flip qx)) pq
  obtain ⟨z, hz, zp, zx, zc, zy, zq⟩ := F.pentagon _ _ _ _ _ (D.inside ic)
    (B.edge_of_no_chord pcx xcc pc) (B.edge_of_no_chord xcc ccy xy)
    (B.edge_of_no_chord ccy ycq cq) (B.edge_of_no_chord ycq (B.flip pq) yp)
    (B.edge_of_no_chord (B.flip pq) pcx qx) pc xy cq yp qx
  obtain ⟨w, cw, image⟩ := D.star (B.sym zc)
  subst z
  have wx := D.link ic (.inr (A.sym cw)) (A.flip xc) (.inr zx)
  have wy := D.link ic (.inr (A.sym cw)) cy (.inr zy)
  have wp := D.link ix wx (A.flip px) (.inr zp)
  have wq := D.link iy wy yq (.inr zq)
  by_cases iw : inner w
  · exact D.link iw (A.flip wp) wq pq
  · have xnc : x ≠ c := fun e => xy (e ▸ ccy)
    have ync : y ≠ c := fun e => xy (e ▸ xcc)
    have xny : x ≠ y := fun e => xy (.inl (congrArg f e))
    have cx := (A.flip xc).resolve_left (Ne.symm xnc)
    have cy' := cy.resolve_left (Ne.symm ync)
    exact False.elim (D.blank cw iw ix iy xnc ync xny cx cy'
      (edge_of_reflected wx zx) (edge_of_reflected wy zy) hz)

include D F in
theorem reflect {p q} (h : B.Close (f p) (f q)) : A.Close p q := by
  obtain ⟨x, ix, px, xc⟩ := D.spoke p
  obtain ⟨y, iy, qy, yc⟩ := D.spoke q
  exact D.four F ix iy px xc (A.flip yc) (A.flip qy) h

include D F in
/-- Injectivity and the induced-subgraph conclusion in Definition 14. -/
theorem induced : (∀ {p q}, f p = f q → p = q) ∧
    (∀ p q, B.adj (f p) (f q) ↔ A.adj p q) := by
  constructor
  · intro p q eq
    rcases D.reflect F (.inl eq) with e | e
    · exact e
    · exact False.elim (B.irr _ (eq ▸ D.hom e))
  · exact fun _ _ => ⟨fun h => edge_of_reflected (D.reflect F (.inr h)) h, D.hom⟩

end Development
end Graph
end Promotion
