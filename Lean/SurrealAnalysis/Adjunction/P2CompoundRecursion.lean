import SurrealAnalysis.Adjunction.P2CompoundSyntax

/-! Canonical evaluation, separation and uniqueness for the slot grammar.
Recursive evaluations are local to strictly smaller tuple masses.
The totalization is auxiliary. Admission always requires defined terms
and actual separated cuts. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open scoped Dissertation.Phase2.Cuesta Classical
variable {n : ℕ} {I : Type u} {ar : I → ℕ} {recurs : Bool}
  {G : ∀ i, Op.{u} (ar i)} {f g : Op.{u} n} {x : Inputs n}
  {s : Set (Slot n)} {v w : Supply.{u} n}

/-- The two supplied readings agree on the actual variables. The two
functions agree at every recursive call whose variables are available. -/
structure Agreement (f g : Op.{u} n) (x : Inputs n) (v w : Supply n)
    (s : Set (Slot n)) : Prop where
  slots : ∀ j ∈ s, v j = w j
  calls : ∀ p : Pattern n, p.slots ⊆ s → f (p.tuple x v) = g (p.tuple x v)

theorem Generator.agree (h : Agreement f g x v w s) (a : Generator n ar recurs)
    (u : a.slots ⊆ s) :
    a.value G f x v = a.value G g x w := by
  cases a with
  | earlier i r =>
    exact congrArg (G i) (funext fun j => h.slots _ (u ⟨j,rfl⟩))
  | call _ p =>
    rw [value,value,h.calls p u]
    apply congrArg g
    funext i
    simp only [Pattern.tuple]
    split
    · rfl
    next b e => exact h.slots (i,b) (u e)

theorem Affine.agree (h : Agreement f g x v w s) (a : Affine n ar recurs)
    (u : a.slots ⊆ s) :
    a.value G f x v = a.value G g x w := by
  have same (p : Coeff n ar recurs) (e : p.slots Generator.slots ⊆ s) :
      p.value (Generator.value G f x v) = p.value (Generator.value G g x w) :=
    Polynomial.congr p (Generator.agree h) e
  unfold value
  dsimp only
  rw [same a.c₁ (fun _ e => u (.inl e)),same a.c₂ (fun _ e => u (.inr (.inl e)))]
  congr 2
  apply congrArg (G a.op)
  funext i
  rw [same (a.bias i) (fun _ e => u (.inr (.inr (.inr ⟨i,e⟩))))]
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro j _
  rw [same (a.matrix i j) (fun _ e => u (.inr (.inr (.inl ⟨i,j,e⟩))))]

theorem Fraction.agree (t : Fraction n ar) (h : Agreement f g x v w t.slots) :
    t.value G f x v = t.value G g x w := by
  have d : Agreement (fun _ => 0) (fun _ => 0) x v w t.slots :=
    ⟨h.slots,fun _ _ => rfl⟩
  unfold value den
  exact congrArg₂ (· / ·)
    (Polynomial.congr t.numerator (Affine.agree h) (Set.subset_union_left))
    (Polynomial.congr t.denominator (Affine.agree d) (Set.subset_union_right))

theorem Fraction.canonical (t : Fraction n ar)
    (a : Args (fun i => SurdReview.canonical (x i)) t.slots)
    (ih : ∀ y, Shorter y x → f y = g y) :
    t.value G f x (supply a) = t.value G g x (supply a) :=
  t.agree ⟨fun _ _ => rfl,fun p u =>
    ih _ (p.descent x (supply a) (fun j e => assigned_prior a j (u e)))⟩

theorem Family.locality (T : Family n ar) (ih : ∀ y, Shorter y x → f y = g y) :
    Eval.values (T.terms G f) (Eval.canonical_input x) =
      Eval.values (T.terms G g) (Eval.canonical_input x) := by
  apply congrArg Set.range
  funext a
  exact (T.term a.1).canonical a.2 ih

theorem Rule.locality (T : Rule n ar) (ih : ∀ y, Shorter y x → f y = g y) :
    T.cut G f x = T.cut G g x :=
  congrArg₂ Sides.mk (T.left.locality ih) (T.right.locality ih)

variable (G) (T : Rule n ar)

def read (A : Sides.{u}) :=
  if h : ∃ y, Presents A y then h.choose else 0

theorem read_eq {A : Sides.{u}} {y : Surreal} (h : Presents A y) : read A = y := by
  rw [read,dif_pos (show ∃ z, Presents A z from ⟨y,h⟩)]
  exact unique_value (Exists.choose_spec _) h

def fill (x : Inputs.{u} n) (prev : ∀ y, Shorter y x → Surreal.{u}) : Op n :=
  fun y => if h : Shorter y x then prev y h else 0

def construct : Op.{u} n :=
  (tuple_wf n).fix (C := fun _ => Surreal.{u})
    (fun x prev => read (T.cut G (fill x prev) x))

theorem construction (x : Inputs.{u} n) :
    construct G T x = read (T.cut G (construct G T) x) := by
  conv => lhs; unfold construct; rw [WellFounded.fix_eq]
  apply congrArg read
  apply Rule.locality
  intro y h
  simp only [fill,dif_pos h]
  rfl

theorem evaluation (sep : ∀ x, Separated (T.cut G (construct G T) x)) (x : Inputs n) :
    Presents (T.cut G (construct G T) x) (construct G T x) := by
  obtain ⟨y,p,_⟩ := Eval.output_exists (T.eval G (construct G T)) (Eval.canonical_input x) (sep x)
  have e : construct G T x = y := (construction G T x).trans (read_eq p)
  rw [e]
  exact p

theorem uniqueness (ok : ∀ x, Presents (T.cut G f x) (f x)) : f = construct G T := by
  funext x
  induction x using (tuple_wf n).induction with
  | h x ih =>
    rw [construction,← T.locality (G := G) ih,read_eq (ok x)]

def Accepted (f : Op.{u} n) :=
  0 < n ∧ T.valid G ∧ Eval.Tests (T.eval G f) f

theorem accepted_iff (f : Op.{u} n) :
    Accepted G T f ↔ 0 < n ∧ T.valid G ∧ f = construct G T ∧ Eval.Uniform (T.eval G f) f := by
  unfold Accepted
  rw [← Eval.equiv_uniformity]
  exact ⟨fun ⟨p,v,h⟩ => ⟨p,v,uniqueness G T (Eval.canonical_value h),h⟩,
    fun ⟨p,v,_,h⟩ => ⟨p,v,h⟩⟩

/-- The earlier symbols are supplied independently. Only the new symbol
recurses in its displayed rule. Composition has no such self-reference. -/
inductive Generated : {n : ℕ} → Op.{u} n → Prop
  | literal {n} (a : Surreal.{u}) : Generated (fun _ : Inputs n => a)
  | coord {n} (i : Fin n) : Generated (fun x : Inputs n => x i)
  | comp {k n} {g : Op k} {a : Fin k → Op n} :
      Generated g → (∀ i, Generated (a i)) → Generated (fun x => g (fun i => a i x))
  | adj {n} {f : Op n} {I : Type u} {ar : I → ℕ} {G : ∀ i, Op (ar i)} (T : Rule n ar) :
      (∀ i, Generated (G i)) → Accepted G T f → Generated f

end Dissertation.Phase2.Compounds.Syntax
