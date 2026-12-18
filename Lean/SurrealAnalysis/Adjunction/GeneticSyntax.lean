import SurrealAnalysis.RecursiveBounds.PresentationBounds

/-! B060–61. A typed syntax sufficient for Chapter 3. The option language
deliberately allows more nesting than the displayed localized rings.
A term has a single interpretation on all its canonical assignments.
Division records the equation because the surreal API supplies a ring.
No preservation or rank premise occurs in the syntax. -/
noncomputable section
universe u v
namespace Dissertation.SurdReview.Genetic
open Dissertation.B045.Address Dissertation.B060

abbrev Op (n : ℕ) := Inputs.{u} n → Surreal.{u}
variable {n : ℕ} {I : Type v} {ar : I → ℕ}

structure Mask (n : ℕ) where
  left : Fin n → Prop
  right : Fin n → Prop

abbrev Choices (m : Mask n) (x : Inputs.{u} n) :=
  Assign (fun i => canonical (x i)) m.left m.right

private theorem side_small (x : Surreal.{u}) (s : Set Surreal.{u})
    (h : ∀ y ∈ s, Prior y x) : Small.{u} s := by
  let f : s → Set.Iio (length x) := fun y => ⟨length y.val,prior_shorter (h _ y.property)⟩
  apply small_of_injective (f := f)
  intro a b e
  exact Subtype.ext (prefix_unique (h _ a.property).1 (h _ b.property).1 (congrArg Subtype.val e))

instance choices_small (m : Mask n) (x : Inputs.{u} n) : Small.{u} (Choices m x) := by
  haveI l : ∀ i, Small.{u} (canonical (x i)).L := fun i =>
    side_small _ _ (fun _ h => h.1)
  haveI r : ∀ i, Small.{u} (canonical (x i)).R := fun i =>
    side_small _ _ (fun _ h => h.1)
  unfold Choices Assign Slots
  infer_instance

abbrev Eval (m : Mask n) := ∀ x : Inputs.{u} n, Choices m x → Surreal.{u}

/-- Each slot is shared across occurrences in this term. Enlarging a
mask may erase an option, so the declared mask is part of the code. -/
inductive Expr (G : ∀ i, Op.{u} (ar i)) (f : Op.{u} n) (m : Mask n) : Eval.{u} m → Prop
  | coord (i : Fin n) : Expr G f m (fun x _ => x i)
  | left (i : {i // m.left i}) : Expr G f m (fun _ a => (a.1 i).val)
  | right (i : {i // m.right i}) : Expr G f m (fun _ a => (a.2 i).val)
  | call (y : ∀ x : Inputs.{u} n, Choices m x → Inputs.{u} n)
      (prior : ∀ x a i, (word (y x a i)).Prefix (word (x i)))
      (strict : ∀ x a, y x a ≠ x) : Expr G f m (fun x a => f (y x a))
  | app (i : I) (v : Fin (ar i) → Eval m) (t : ∀ j, Expr G f m (v j)) :
      Expr G f m (fun x a => G i (fun j => v j x a))
  | add {v w} : Expr G f m v → Expr G f m w → Expr G f m (fun x a => v x a + w x a)
  | sub {v w} : Expr G f m v → Expr G f m w → Expr G f m (fun x a => v x a - w x a)
  | mul {v w} : Expr G f m v → Expr G f m w → Expr G f m (fun x a => v x a * w x a)
  | div {v w z : Eval m} : Expr G f m v → Expr G f m w →
      (∀ x a, w x a ≠ 0) → (∀ x a, z x a * w x a = v x a) → Expr G f m z

/-- Constants in expressions use nullary symbols in G. -/
structure Family (G : ∀ i, Op.{u} (ar i)) (f : Op.{u} n) where
  index : Type u
  slots : index → Mask n
  value : ∀ k, Eval.{u} (slots k)
  syntax_ok : ∀ k, Expr G f (slots k) (value k)

variable {G : ∀ i, Op.{u} (ar i)} {f : Op.{u} n}

abbrev Family.Args (s : Family G f) (x : Inputs n) := Σ k, Choices (s.slots k) x

def Family.run (s : Family G f) (x : Inputs n) (a : s.Args x) := s.value a.1 x a.2

def cuts (l r : Family G f) (x : Inputs n) : Sides :=
  ⟨Set.range (l.run x),Set.range (r.run x)⟩

structure Adjunction (G : ∀ i, Op.{u} (ar i)) (f : Op.{u} n) where
  left : Family G f
  right : Family G f
  between : ∀ x, Between (cuts left right x) (f x)
  cofinal : ∀ x, Dominates (cuts left right x) (canonical (f x))

/-- This is a sufficient language for bounding total functions, allowing
canonical output tests alone. Uniformity on other cuts is separate. -/
inductive Presentation : {n : ℕ} → Op.{u} n → Type (u+1)
  | literal {n} (c : Surreal.{u}) : Presentation (fun _ : Inputs n => c)
  | coord {n} (i : Fin n) : Presentation (fun x : Inputs n => x i)
  | add {n} {a b : Op n} : Presentation a → Presentation b → Presentation (fun x => a x + b x)
  | sub {n} {a b : Op n} : Presentation a → Presentation b → Presentation (fun x => a x - b x)
  | mul {n} {a b : Op n} : Presentation a → Presentation b → Presentation (fun x => a x * b x)
  | comp {k n} {g : Op k} {a : Fin k → Op n} :
      Presentation g → (∀ i, Presentation (a i)) → Presentation (fun x => g (fun i => a i x))
  | adj {n} {f : Op n} {I : Type u} {ar : I → ℕ} {G : ∀ i, Op (ar i)} :
      (∀ i, Presentation (G i)) → Adjunction G f → Presentation f

def Admitted (f : Op.{u} n) := Nonempty (Presentation f)

end Dissertation.SurdReview.Genetic
