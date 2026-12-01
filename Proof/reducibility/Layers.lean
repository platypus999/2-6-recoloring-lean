import reducibility.Conditional

/-! Each layer is an upper bound on the forbidden-color matrices possible
after assigning one more ring vertex. Every transition and color renaming in
the untrusted certificate is validated. -/
namespace Recolor.Layers
open Recolor.Orbits Recolor.Catalog

def unpack (row : Nat) (c : Color) : Nat := (row >>> (7*c.val)) % 128

structure Layer where
  caps : Array Nat
  routes : Array Nat

def maps (p : Key) (f g : Color → Nat) (t : Nat) : Bool :=
  (List.finRange 6).all fun c =>
    slot (revPerm t) (slot (srcPerm t) c) == c &&
    slot (srcPerm t) (slot (revPerm t) c) == c &&
    col p (slot (srcPerm t) c) == col p c &&
    (f c &&& g (slot (srcPerm t) c)) == f c

def checkLayer (p : Key) (a b : Nat) (prev : Array Nat) (L : Layer) : Bool :=
  prev.toList.zipIdx.all fun (s,i) => (List.finRange 6).all fun c =>
    if acceptsMask (col p c) a then
      let t := ticket L.routes (6*i+c.val)
      match L.caps[repIndex t]? with
      | none => false
      | some d => maps p (insertAt (unpack s) c b) (unpack d) t
    else true

def checkEnd (prev : Array Nat) (outs : Array Key) (routes : Array Nat) : Bool :=
  prev.toList.zipIdx.all fun (s,i) =>
    let t := ticket routes i
    match outs[repIndex t]? with
    | none => false
    | some g => maps [] (unpack s) (col g) t

def audit (p : Key) (outs : Array Key) (endRoutes : Array Nat) : Array Nat → List (Nat × Nat) → List Layer → Bool
  | prev, [], [] => checkEnd prev outs endRoutes
  | prev, (a,b)::rs, L::ls => checkLayer p a b prev L && audit p outs endRoutes L.caps rs ls
  | _, _, _ => false

def Included (μ : PalettePermutation) (f g : Color → Nat) : Prop :=
  ∀ c i, (f c).testBit i = true → (g (μ.toFun c)).testBit i = true

theorem maps_sound {p f g t} (h : maps p f g t = true) :
    ∃ μ : PalettePermutation, preserves p μ ∧ Included μ f g := by
  simp only [maps,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  let μ : PalettePermutation := ⟨slot (srcPerm t),slot (revPerm t),
    fun c => (h c (mem_finRange c)).1.1.1, fun c => (h c (mem_finRange c)).1.1.2⟩
  refine ⟨μ,fun c => (h c (mem_finRange c)).1.2,?_⟩
  intro c i hi
  have he := congrArg (fun n : Nat => n.testBit i) (h c (mem_finRange c)).2
  simpa [Nat.testBit_and,hi,μ] using he

def Present (p : Key) (f : Color → Nat) (prev : Array Nat) : Prop :=
  ∃ s ∈ prev.toList, ∃ μ : PalettePermutation, preserves p μ ∧ Included μ f (unpack s)

private theorem at_zip {α : Type} (xs : List α) {x : α} (mem : x ∈ xs) :
    ∃ i, (x,i) ∈ xs.zipIdx := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨i,List.mem_iff_getElem.mpr ⟨i,by simpa using hi,by simp [eq]⟩⟩

private theorem array_member {α : Type} {xs : Array α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : x ∈ xs.toList := by
  obtain ⟨hi,e⟩ := Array.getElem?_eq_some_iff.mp h
  exact List.mem_iff_getElem.mpr ⟨i,by simpa using hi,by simpa using e⟩

private theorem layer_sound {p : Key} {a b : Nat} {prev : Array Nat} {L : Layer}
    (ok : checkLayer p a b prev L = true) {f : Color → Nat} (pre : Present p f prev) (c : Color)
    (eligible : acceptsMask (col p c) a = true) :
    Present p (insertAt f c b) L.caps := by
  obtain ⟨s,hs,μ,hμ,inc⟩ := pre
  obtain ⟨i,hi⟩ := at_zip _ hs
  let j := μ.toFun c
  let t := ticket L.routes (6*i+j.val)
  have branch := List.all_eq_true.mp (List.all_eq_true.mp ok (s,i) hi) j (mem_finRange j)
  have yes : acceptsMask (col p j) a = true := (hμ c) ▸ eligible
  simp only [yes,if_true] at branch
  change (match L.caps[repIndex t]? with | none => false | some d => maps p (insertAt (unpack s) j b) (unpack d) t) = true at branch
  cases hd : L.caps[repIndex t]? with
  | none => simp [hd] at branch
  | some d =>
    rw [hd] at branch
    obtain ⟨τ,hτ,cap⟩ := maps_sound branch
    refine ⟨d,array_member hd,compPerm τ μ,fun z => (hτ _).trans (hμ z),?_⟩
    intro z n hit
    apply cap (μ.toFun z) n
    by_cases eq : z = c
    · subst z
      simp [insertAt,j,Nat.testBit_or] at hit ⊢
      exact hit.elim (fun h => .inl (inc c n h)) Or.inr
    · have neq : μ.toFun z ≠ j := fun he => eq (μ.injective he)
      simpa only [insertAt,if_neg neq] using inc z n (by simpa [insertAt,eq] using hit)

def total {R : Type} (b : R → Nat) (ρ : R → Color) (rs : List R) (f : Color → Nat) :=
  rs.foldl (fun g r => insertAt g (ρ r) (b r)) f

private theorem audit_sound {R : Type} (p : Key) (a b : R → Nat) (ρ : R → Color)
    (outs : Array Key) (endRoutes : Array Nat) (prev : Array Nat) (rs : List R) (ls : List Layer)
    (f : Color → Nat) (pre : Present p f prev)
    (ok : audit p outs endRoutes prev (rs.map (fun r => (a r,b r))) ls = true)
    (elig : ∀ r ∈ rs, acceptsMask (col p (ρ r)) (a r) = true) :
    ∃ k ∈ outs.toList, ∃ π : PalettePermutation, Included π (total b ρ rs f) (col k) := by
  induction rs generalizing prev ls f with
  | nil =>
    cases ls with
    | cons _ _ => exact False.elim (Bool.false_ne_true ok)
    | nil =>
      obtain ⟨s,hs,μ,_,inc⟩ := pre
      obtain ⟨i, hi⟩ := at_zip _ hs
      have branch := List.all_eq_true.mp ok (s,i) hi
      let t := ticket endRoutes i
      change (match outs[repIndex t]? with | none => false | some g => maps [] (unpack s) (col g) t) = true at branch
      cases hk : outs[repIndex t]? with
      | none => simp [hk] at branch
      | some k =>
        rw [hk] at branch
        obtain ⟨τ,_,cap⟩ := maps_sound branch
        exact ⟨k,array_member hk,compPerm τ μ,fun c n hit => cap _ n (inc c n hit)⟩
  | cons r rs ih =>
    cases ls with
    | nil => exact False.elim (Bool.false_ne_true ok)
    | cons L ls =>
      change (checkLayer p (a r) (b r) prev L && _) = true at ok
      rw [Bool.and_eq_true] at ok
      exact ih L.caps ls _ (layer_sound ok.1 pre (ρ r) (elig r List.mem_cons_self)) ok.2
        (fun x h => elig x (List.mem_cons_of_mem r h))

theorem total_bit {R : Type} (b : R → Nat) (ρ : R → Color) (rs : List R) (f : Color → Nat)
    (c : Color) (n : Nat) : (total b ρ rs f c).testBit n = true ↔
      (f c).testBit n = true ∨ ∃ r ∈ rs, ρ r = c ∧ (b r).testBit n = true := by
  induction rs generalizing f with
  | nil => simp [total]
  | cons r rs ih =>
    change (total b ρ rs (insertAt f (ρ r) (b r)) c).testBit n = true ↔ _
    rw [ih]
    by_cases eq : c = ρ r
    · subst c; simp [insertAt,Nat.testBit_or,or_assoc]
    · simp [insertAt,eq,Ne.symm eq]

def fields (s : Drawing) (prior : Option (List Nat)) (labels : List Nat) : List (Nat × Nat) :=
  (List.finRange s.boundary.length).map fun r => (prior.elim 0 (fun z => tag s z r),tag s labels r)

def Allows (s : Drawing) (labels : List Nat) (k : Key) (ρ : s.R → Color) (π : PalettePermutation) :=
  ∀ (i : Fin labels.length) (r : s.R) (c : Color), r ∈ s.ringNeighbors (labels.get i) →
    π.toFun c = ρ r → (col k c).testBit i.val = true

theorem output (s : Drawing) (prior : Option (List Nat)) (p labels : List Nat)
    (ρ : s.R → Color) (outs : List Key) (routes : Array Nat) (ls : List Layer)
    (ok : audit p outs.toArray routes #[0] (fields s prior labels) ls = true)
    (h : ∀ r, acceptsMask (col p (ρ r)) (prior.elim 0 (fun z => tag s z r)) = true) :
    ∃ k ∈ outs, ∃ π : PalettePermutation, Allows s labels k ρ π := by
  have init : Present p (fun _ => 0) #[0] :=
    ⟨0,by simp,idPerm,fun _ => rfl,fun _ _ hit => by simp [Nat.zero_testBit] at hit⟩
  obtain ⟨k,hk,π,inc⟩ := audit_sound p (fun r => prior.elim 0 (fun z => tag s z r)) (tag s labels) ρ
    outs.toArray routes #[0] (List.finRange _) ls _ init ok (fun r _ => h r)
  refine ⟨k,by simpa using hk,⟨π.invFun,π.toFun,π.rightInv,π.leftInv⟩,?_⟩
  intro i r c edge colEq
  have bit := inc (π.invFun c) i.val ((total_bit _ _ _ _ _ _).mpr
    (.inr ⟨r,mem_finRange _,colEq.symm,(tag_bit _ _ _ _).mpr edge⟩))
  simpa [π.rightInv] using bit

theorem primary (s : Drawing) (labels : List Nat) (ρ : s.R → Color) (outs : List Key)
    (routes : Array Nat) (ls : List Layer)
    (ok : audit [] outs.toArray routes #[0] (fields s none labels) ls = true) :
    ∃ k ∈ outs, ∃ π, Allows s labels k ρ π :=
  output _ _ _ _ _ _ _ _ ok (by intro r; simp [acceptsMask])

theorem exceptional (s : Drawing) (first p labels : List Nat) (ρ : s.R → Color) (π : PalettePermutation)
    (bound : Allows s first p ρ π) (outs : List Key) (routes : Array Nat) (ls : List Layer)
    (ok : audit p outs.toArray routes #[0] (fields s (some first) labels) ls = true) :
    ∃ k ∈ outs, ∃ τ, Allows s labels k ρ τ := by
  let norm := π.invFun ∘ ρ
  have elig : ∀ r : s.R, acceptsMask (col p (norm r)) (tag s first r) = true := by
    intro r
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases on : (tag s first r).testBit j = true
    · have mem := (bitMask_bit _ j).mp on
      obtain ⟨i,_,ij⟩ := List.mem_map.mp mem
      subst j
      have one := bound i r (norm r) ((tag_bit s first r i).mp on) (π.rightInv _)
      simp [one,on]
    · simp [Bool.eq_false_iff.mpr on]
  obtain ⟨k,hk,τ,cap⟩ := output s (some first) p labels norm outs routes ls ok elig
  refine ⟨k,hk,compPerm π τ,?_⟩
  intro i r c ed eq
  apply cap i r c ed
  have tmp := congrArg π.invFun eq
  simpa [compPerm,norm,π.leftInv] using tmp
end Recolor.Layers
