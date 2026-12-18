import SurrealAnalysis.Runs.P2SignReal

/-! The coefficient-lifting statement as written on surreal exponents and
real coefficients. The equivalence allows the exact item (17) to be used
as input to items (18) and (23). No coefficient estimate is postulated. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B045 Dissertation.B045.Scale
open Dissertation.B047 (nu power onto)
open Dissertation.B060 (length)
open Dissertation.SurdReview
open Dissertation.Phase2.Cuesta
open Ordinal
open scoped NaturalOps

def Inequality (a b : Surreal.{u}) := length (a*b) ≤ length a ⨳ length b

def LiftStatement : Prop :=
  ∀ x y : Surreal.{u}, Inequality (omegaMap x) (omegaMap y) →
    ∀ r s : ℝ, Inequality (omegaMap x * real r) (omegaMap y * real s)

theorem pure_characterization {a : Surreal.{u}} {d : Scale.{u}}
    (h : d.strict.Simple a) (t : d.weak.mem a) :
    a = d.val * real (coeff a d) := by
  rw [← term_eq,term,d.strict.same h,d.weak.trunc_zero t,_root_.sub_zero]

theorem lift_iff : LiftStatement.{u} ↔ CoefficientLift.{u} := by
  constructor
  · intro p d e q a b ha ta hb tb
    have h : Inequality (omegaMap (power d)) (omegaMap (power e)) := by
      rw [scale_value,scale_value]
      exact q
    have t := p _ _ h (coeff a d) (coeff b e)
    rw [scale_value,scale_value,← pure_characterization ha ta,← pure_characterization hb tb] at t
    exact t
  intro p x y h r s
  obtain ⟨d,rfl⟩ := onto x
  obtain ⟨e,rfl⟩ := onto y
  rw [scale_value,scale_value] at h ⊢
  rw [← pure_eq,← pure_eq,← pure_term d r,← pure_term e s]
  exact p d e h _ _ (Scale.pure _ _) (size_of_term _ _) (Scale.pure _ _) (size_of_term _ _)

theorem pair_product (p : LiftStatement.{u}) (x y : Surreal.{u}) (r s : ℝ) :
    Inequality (omegaMap x * real r) (omegaMap y * real s) := by
  apply p x y
  obtain ⟨d,rfl⟩ := onto x
  obtain ⟨e,rfl⟩ := onto y
  rw [scale_value,scale_value]
  exact scale_estimate (lift_iff.mp p) d e

theorem weak_birthday (p : LiftStatement.{u}) (x y : Surreal.{u}) :
    length (x*y) ≤ omega0 ⨳ (length x ⨳ length x) ⨳ (length y ⨳ length y) :=
  weak_product (lift_iff.mp p) x y

theorem collected_bound (x : Surreal.{u}) (D : Ordinal.{u})
    (h : ∀ d ∈ active x, length (omegaMap (power d) * real (coeff x d)) ≤ D) :
    length x ≤ D ⨳ nu x := by
  refine support_bound x D ?_
  intro e he
  rw [term_eq,← scale_value]
  exact h _ he

theorem collected_term (x : Surreal.{u}) (e : Scale.{u}) :
    length (omegaMap (power e) * real (coeff x e)) ≤ length x := by
  rw [scale_value,← term_eq]
  exact term_length x e

theorem real_keycor (x : Surreal.{u})
    (h : x = joinWords (Blocks.reducedTerm x real) (nu x)) :
    length x = ordinalSum (fun i => length (Blocks.reducedTerm x real i)) (nu x) :=
  Blocks.keycor x _ h

end Dissertation.Phase2.Signs.Facts
