import SurrealAnalysis.Ancestors.P2CompoundClosure
import Mathlib.Algebra.Polynomial.Eval

/-! §3.1, basicgenefacts (1) and (2). Ordinary Mathlib polynomials with
arbitrary surreal coefficients. A reciprocal is used only on the specified
domain and only when supplied as a partial operation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview
open scoped Dissertation.Phase2.Cuesta

def GeneticUnary (f : Surreal.{u} → Surreal.{u}) :=
  Generated (fun x : Inputs 1 => f (x 0))

theorem unary_closure {f g : Surreal.{u} → Surreal.{u}}
    (a : GeneticUnary f) (b : GeneticUnary g) :
    GeneticUnary (fun x => f x + g x) ∧ GeneticUnary (fun x => f x * g x) ∧
    GeneticUnary (f ∘ g) :=
  ⟨Generated.add a b,Generated.mul a b,Generated.compose a b⟩

theorem polynomial (p : _root_.Polynomial Surreal.{u}) :
    GeneticUnary (fun x => p.eval x) := by
  induction p using _root_.Polynomial.induction_on with
  | h_C a =>
    simp only [_root_.Polynomial.eval_C]
    exact Generated.literal _
  | h_add p q hp hq =>
    simp only [_root_.Polynomial.eval_add]
    exact (unary_closure hp hq).1
  | h_monomial n a h =>
    simp only [pow_succ,← mul_assoc,_root_.Polynomial.eval_mul_X]
    exact Generated.mul h (.coord 0)

/-- Explicit domain rules, parameterized by the permitted partial unary
operations. These neither extend an operation through a pole nor infer
its total genetic admission. -/
structure DomainRules (On : Set Surreal.{u} → (Surreal.{u} → Surreal.{u}) → Prop) : Prop where
  restrict : ∀ {D f}, GeneticUnary f → On D f
  product : ∀ {D f g}, On D f → On D g → On D (fun x => f x * g x)
  compose : ∀ {D E f g}, On E f → On D g → Set.MapsTo g D E → On D (f ∘ g)

theorem quotient_on {On : Set Surreal.{u} → (Surreal.{u} → Surreal.{u}) → Prop}
    (r : DomainRules On) (inverse : On {x | x ≠ 0} (·⁻¹))
    (p q : _root_.Polynomial Surreal.{u}) {D : Set Surreal}
    (guard : ∀ x ∈ D, q.eval x ≠ 0) :
    On D (fun x => p.eval x / q.eval x) := by
  simp only [div_eq_mul_inv]
  exact r.product (r.restrict (polynomial p))
    (r.compose inverse (r.restrict (polynomial q)) guard)

theorem rational_step_option {On : Set Surreal.{u} → (Surreal.{u} → Surreal.{u}) → Prop}
    (r : DomainRules On) (inverse : On {x | x ≠ 0} (·⁻¹)) :
    On Set.univ (fun x => x / (1+x^2)) := by
  have h (x : Surreal.{u}) : 0 < 1+x^2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)
  have t : GeneticUnary (fun x : Surreal.{u} => 1+x^2) := by
    simp only [pow_two]
    exact Generated.add (.literal 1) (.mul (.coord 0) (.coord 0))
  simp only [div_eq_mul_inv]
  exact r.product (f := fun x => x) (r.restrict (Generated.coord 0))
    (r.compose inverse (r.restrict t) (fun x _ => (h x).ne'))

end Dissertation.Phase2.Compounds.Syntax
