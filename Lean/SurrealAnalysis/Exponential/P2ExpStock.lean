import SurrealAnalysis.Adjunction.P2CompoundBasic
import SurrealAnalysis.Exponential.P2SignGOrdinals

/-! §6.3, Corrections 35 and 117. Earlier operations for one exponential
adjunction. Use n! times the Taylor polynomial, clearing both sides of
each fraction by the same positive factor. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.GuardComparison Dissertation.ExpOptions
open scoped Dissertation.Phase2.Cuesta
open Syntax

def above (x : Surreal.{u}) := Ordinal.toSurreal (ceiling x).choose

def cap (x : Surreal.{u}) := omegaMap (omegaMap (above x + 1))

theorem above_generated : Generated (liftOne above.{u}) := by
  let l : ULift.{u} Bool → Pol.{u} 1 := fun i =>
    if i.down then variableTerm true else .lit 0
  apply generated_plain (l := l) (r := fun i : PEmpty.{u+1} => nomatch i) (by decide)
  intro x C p
  unfold Eval.output Rule.eval
  dsimp only
  have a := slot_free (G := ids) (f := liftOne above) (T := options l) p
    (by rintro ⟨_|_⟩ <;> simp [l,options,plain,Fraction.slots,Polynomial.slots,
      variableTerm,Affine.slots])
    (fun i => if i.down then x 0 else 0) (by
      rintro ⟨_|_⟩ v <;> dsimp only [options] <;> rw [plain_value]
      · rfl
      exact variable_value)
  have b : Set.range (fun i : ULift.{u} Bool => if i.down then x 0 else 0) = {0,x 0} := by
    ext y
    constructor
    · rintro ⟨⟨_|_⟩,rfl⟩
      · exact .inl rfl
      exact .inr rfl
    rintro (rfl|e)
    · exact ⟨⟨false⟩,rfl⟩
    exact ⟨⟨true⟩,Eq.symm e⟩
  rw [a.trans b]
  have h : Eval.values ((options (fun i : PEmpty.{u+1} => nomatch i)).terms ids
      (liftOne above)) p = ∅ := by
    ext y
    rw [mem_iff]
    exact ⟨fun ⟨i,_⟩ => PEmpty.elim i,fun e => False.elim e⟩
  rw [h]
  exact (ceiling (x 0)).choose_spec.1

theorem cap_generated : Generated (liftOne cap.{u}) :=
  generated_omega.compose (generated_omega.compose (above_generated.add (.literal 1)))

theorem power_generated (n : ℕ) : Generated (fun x : Inputs.{u} 1 => x 0 ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .literal _
  | succ n h => simp only [pow_succ]; exact h.mul (.coord 0)

theorem poly_generated (n : ℕ) : Generated (fun x : Inputs.{u} 1 => P (x 0) n) := by
  induction n with
  | zero => exact .literal 1
  | succ n ih => exact ((Generated.literal _).mul ih).add (power_generated _)

theorem taylor (t : Surreal.{u}) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), t^i / F i) * F n = P t n := by
  simp only [div_eq_mul_inv]
  exact clears_series (c := fun i => (F i)⁻¹) (fun i => inv_mul_cancel₀ (F_pos i).ne') t n

/-- The earlier unit step includes zero. Complement its reflection for
the strict selector, in particular at a zero of an odd truncation. -/
theorem strict_generated : Generated (liftOne step.{u}) := by
  have e : liftOne step.{u} = fun x => 1 - U (fun _ => -x 0) := by
    funext x
    by_cases h : 0 < x 0 <;> simp [liftOne,step,U,Dissertation.Selectors.step,h]
  rw [e]
  exact (Generated.literal 1).sub (generated_step.compose (Generated.coord 0).neg)

theorem positive_part : Generated (fun x : Inputs.{u} 1 => max (x 0) 0) := by
  have e : (fun x : Inputs.{u} 1 => max (x 0) 0) = fun x => U x * x 0 := by
    funext x
    rcases lt_or_ge (x 0) 0 with h|h
    · simp [U,Dissertation.Selectors.step,h,max_eq_right h.le]
    simp [U,Dissertation.Selectors.step,not_lt.mpr h,max_eq_left h]
  rw [e]
  exact generated_step.mul (.coord 0)

inductive Name : Type u
  | ident | bound | poly (n : ℕ) | test (n : ℕ) | safe (n : ℕ)

abbrev ar (_ : Name.{u}) := 1

def stock : ∀ i, Op.{u} (ar i)
  | .ident => fun x => x 0
  | .bound => liftOne cap
  | .poly n => fun x => P (x 0) n
  | .test n => fun x => step (P (x 0) n)
  | .safe n => fun x => P (max (x 0) 0) n

theorem stock_generated (i : Name.{u}) : Generated (stock i) := by
  cases i with
  | ident => exact .coord (0 : Fin 1)
  | bound => exact cap_generated
  | poly n => exact poly_generated n
  | test n => exact strict_generated.compose (poly_generated n)
  | safe n => exact (poly_generated n).compose positive_part

end Dissertation.Phase2.Compounds.Exponential
