import SurrealAnalysis.Uniformity.P2CompoundUniform
import SurrealAnalysis.Fields.P2CuestaField

/-! §3.1 Definition of genetic functions. A single new symbol, finite
arity. Syntactic support is computed before any interpretation. Terms are
displayed representatives of fractions and do not quotient expressions
with different occurrences of variables. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open scoped Dissertation.Phase2.Cuesta Classical
open Dissertation.Phase2.Compounds.Eval (SetInput)
variable {n : ℕ} {I : Type u} {ar : I → ℕ}

abbrev Slot (n : ℕ) := Fin n × Bool
abbrev Supply (n : ℕ) := Slot n → Surreal.{u}

def mask (s : Set (Slot n)) : Mask n :=
  ⟨fun i => (i,false) ∈ s,fun i => (i,true) ∈ s⟩

abbrev Args (C : Fin n → Sides.{u}) (s : Set (Slot n)) :=
  Assign C (mask s).left (mask s).right

/-- Unused entries are immaterial. Their default never licenses an
assignment to an absent but required slot. -/
def supply {C : Fin n → Sides.{u}} {s : Set (Slot n)} (a : Args C s) : Supply n
  | (i,false) => if h : (i,false) ∈ s then (a.1 ⟨i,h⟩).val else 0
  | (i,true) => if h : (i,true) ∈ s then (a.2 ⟨i,h⟩).val else 0

theorem assigned_prior {x : Inputs.{u} n} {s : Set (Slot n)}
    (a : Args (fun i => canonical (x i)) s) :
    ∀ j ∈ s, Prior (supply a j) (x j.1) := by
  rintro ⟨i,_|_⟩ h
  · rw [supply,dif_pos h]
    exact (a.1 ⟨i,h⟩).property.1
  · rw [supply,dif_pos h]
    exact (a.2 ⟨i,h⟩).property.1

structure Pattern (n : ℕ) where
  pick : Fin n → Option Bool
  changes : ∃ i b, pick i = some b

def Pattern.slots (p : Pattern n) : Set (Slot n) :=
  {t | p.pick t.1 = some t.2}

def Pattern.tuple (p : Pattern n) (x : Inputs.{u} n) (v : Supply n) : Inputs n :=
  fun i => match p.pick i with
    | none => x i
    | some b => v (i,b)

theorem Pattern.descent (p : Pattern n) (x : Inputs.{u} n) (v : Supply n)
    (h : ∀ j ∈ p.slots, Prior (v j) (x j.1)) :
    Shorter (p.tuple x v) x := by
  apply canonical_call
  · intro i
    simp only [tuple]
    split
    · exact ⟨le_rfl,fun _ _ => rfl⟩
    next b e => exact (h (i,b) e).1
  · obtain ⟨i,b,e⟩ := p.changes
    intro eq
    exact (h (i,b) e).2 (by simpa only [tuple,e] using congrFun eq i)

theorem Pattern.decreases (p : Pattern n) (x : Inputs.{u} n) (v : Supply n)
    (h : ∀ j ∈ p.slots, Prior (v j) (x j.1)) :
    mass (p.tuple x v) < mass x := mass_lt (p.descent x v h)

theorem unary_pattern (p : Pattern 1) : ∃ b, ∀ i, p.pick i = some b := by
  obtain ⟨j,b,h⟩ := p.changes
  exact ⟨b, fun i => (congrArg p.pick (Subsingleton.elim i j)).trans h⟩

inductive Polynomial (α : Type v)
  | lit (c : Surreal.{u})
  | gen (a : α)
  | add (p q : Polynomial α)
  | sub (p q : Polynomial α)
  | mul (p q : Polynomial α)

namespace Polynomial
variable {α : Type v}

def slots (read : α → Set (Slot n)) : Polynomial α → Set (Slot n)
  | .lit _ => ∅
  | .gen a => read a
  | .add p q | .sub p q | .mul p q => slots read p ∪ slots read q

def value (eval : α → Surreal.{u}) : Polynomial α → Surreal.{u}
  | .lit c => c
  | .gen a => eval a
  | .add p q => value eval p + value eval q
  | .sub p q => value eval p - value eval q
  | .mul p q => value eval p * value eval q

theorem congr {read : α → Set (Slot n)} {f g : α → Surreal.{u}}
    (p : Polynomial α) {s : Set (Slot n)}
    (h : ∀ i, read i ⊆ s → f i = g i) (u : slots read p ⊆ s) :
    value f p = value g p := by
  induction p with
  | lit => rfl
  | gen i => exact h i u
  | add p q l r | sub p q l r | mul p q l r =>
    have w := Set.union_subset_iff.mp u
    rw [value,value,l w.1,r w.2]

end Polynomial

/-- The parameter 'recurs' distinguishes numerator and denominator. -/
inductive Generator (n : ℕ) (ar : I → ℕ) (recurs : Bool)
  | earlier (i : I) (take : Fin (ar i) → Slot n)
  | call (allowed : recurs = true) (p : Pattern n)

variable {recurs : Bool}

def Generator.slots : Generator n ar recurs → Set (Slot n)
  | .earlier _ take => Set.range take
  | .call _ p => p.slots

def Generator.value (G : ∀ i, Op.{u} (ar i)) (f : Op.{u} n) (x : Inputs n) (v : Supply n) :
    Generator n ar recurs → Surreal.{u}
  | .earlier i take => G i (fun j => v (take j))
  | .call _ p => f (p.tuple x v)

abbrev Coeff (n : ℕ) (ar : I → ℕ) (recurs : Bool) :=
  Polynomial.{u,u} (Generator n ar recurs)

structure Affine (n : ℕ) (ar : I → ℕ) (recurs : Bool) where
  op : I
  c₁ : Coeff n ar recurs
  c₂ : Coeff n ar recurs
  matrix : Fin (ar op) → Fin n → Coeff n ar recurs
  bias : Fin (ar op) → Coeff n ar recurs

def Affine.slots (a : Affine n ar recurs) : Set (Slot n) :=
  {j | j ∈ a.c₁.slots Generator.slots ∨ j ∈ a.c₂.slots Generator.slots ∨
    (∃ i k, j ∈ (a.matrix i k).slots Generator.slots) ∨
    ∃ i, j ∈ (a.bias i).slots Generator.slots}

variable (G : ∀ i, Op.{u} (ar i))

def Affine.value (f : Op.{u} n) (x : Inputs n) (v : Supply n)
    (a : Affine n ar recurs) : Surreal.{u} :=
  let c := Polynomial.value (Generator.value G f x v (recurs := recurs))
  c a.c₁ + c a.c₂ * G a.op (fun i => (∑ j, c (a.matrix i j) * x j) + c (a.bias i))

abbrev Poly (n : ℕ) (ar : I → ℕ) (recurs : Bool) :=
  Polynomial.{u,u+1} (Affine n ar recurs)

structure Fraction (n : ℕ) (ar : I → ℕ) where
  numerator : Poly n ar true
  denominator : Poly n ar false

def Fraction.slots (t : Fraction n ar) :=
  t.numerator.slots Affine.slots ∪ t.denominator.slots Affine.slots

def Fraction.den (x : Inputs.{u} n) (v : Supply n) (t : Fraction n ar) :=
  t.denominator.value (Affine.value G (fun _ => 0) x v)

def Fraction.value (f : Op.{u} n) (x : Inputs n) (v : Supply n) (t : Fraction n ar) :=
  t.numerator.value (Affine.value G f x v) / t.den G x v

def Fraction.Positive (t : Fraction n ar) :=
  ∀ x C, SetInput C x → ∀ a : Args C t.slots, 0 < t.den G x (supply a)

structure Family (n : ℕ) (ar : I → ℕ) where
  index : Type u
  term : index → Fraction n ar

def Family.terms (f : Op.{u} n) (T : Family n ar) : Eval.Terms.{u} n :=
  ⟨T.index,fun i => mask (T.term i).slots,fun i x _ _ a => (T.term i).value G f x (supply a)⟩

structure Rule (n : ℕ) (ar : I → ℕ) where
  left : Family n ar
  right : Family n ar

def Rule.valid (T : Rule n ar) :=
  (∀ i, (T.left.term i).Positive G) ∧ ∀ i, (T.right.term i).Positive G

def Rule.eval (f : Op.{u} n) (T : Rule n ar) : Eval.Rule.{u} n :=
  ⟨T.left.terms G f,T.right.terms G f⟩

def Rule.cut (f : Op.{u} n) (T : Rule n ar) (x : Inputs n) :=
  Eval.output (T.eval G f) (Eval.canonical_input x)

end Dissertation.Phase2.Compounds.Syntax
