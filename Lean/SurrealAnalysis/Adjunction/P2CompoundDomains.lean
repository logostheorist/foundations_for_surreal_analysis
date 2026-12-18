import SurrealAnalysis.Adjunction.P2CompoundPolynomial
import SurrealAnalysis.Uniformity.P2CuestaRecursion

/-! §3.1. Restricted unary constructions with the actual reciprocal rule.
An expression's value outside its domain carries no assertion. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.Phase2.Cuesta Dissertation.Phase2.Arithmetic
open scoped Dissertation.Phase2.Cuesta

def reciprocalCut (A : Sides.{u}) (x : Surreal.{u}) :=
  if 0 < x then Inverse.options A x else opposite (Inverse.options (opposite A) (-x))

theorem inverse_presents {x : Surreal.{u}} (hx : x ≠ 0) {A : Sides} (p : Presents A x) :
    Presents (reciprocalCut A x) (x⁻¹) := by
  rcases lt_or_gt_of_ne hx with h|h
  · rw [reciprocalCut,if_neg (lt_asymm h)]
    exact Inverse.negative_uniform h p
  · rw [reciprocalCut,if_pos h]
    exact Inverse.reciprocal_uniform h p

/-- The partial operations include the entire constructions restricted to
a domain, and the inverse with its own four-rule generated option sets.
They close under pointwise multiplication and admissible composition. -/
inductive Partial : Set Surreal.{u} → (Surreal.{u} → Surreal.{u}) → Prop
  | entire {D f} : GeneticUnary f → Partial D f
  | reciprocal (f : Surreal.{u} → Surreal.{u}) :
      (∀ x, x ≠ 0 → ∀ A, Presents A x → Presents (reciprocalCut A x) (f x)) →
      Partial {x | x ≠ 0} f
  | product {D f g} : Partial D f → Partial D g → Partial D (fun x => f x * g x)
  | compose {D E f g} : Partial E f → Partial D g → Set.MapsTo g D E → Partial D (f ∘ g)

theorem partial_rules : DomainRules Partial.{u} :=
  ⟨fun h => .entire h,fun p q => .product p q,fun p q t => .compose p q t⟩

theorem partial_inverse : Partial.{u} {x | x ≠ 0} (·⁻¹) :=
  .reciprocal _ (fun _ h _ p => inverse_presents h p)

theorem partial_quotient (p q : _root_.Polynomial Surreal.{u}) {D : Set Surreal}
    (guard : ∀ x ∈ D, q.eval x ≠ 0) :
    Partial D (fun x => p.eval x / q.eval x) :=
  quotient_on partial_rules partial_inverse p q guard

theorem total_step_option :
    Partial Set.univ (fun x : Surreal.{u} => x / (1+x^2)) :=
  rational_step_option partial_rules partial_inverse

end Dissertation.Phase2.Compounds.Syntax
