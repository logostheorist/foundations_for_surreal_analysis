import SurrealAnalysis.Cuts.P2CuestaConway
import SurrealAnalysis.Fields.P2CuestaInverse
import SurrealAnalysis.Fields.P2Arithmetic
import Mathlib.Algebra.Order.Field.Basic

/-!
Every nonzero surreal has a reciprocal. The scoped field structure reuses
Mathlib's quotient, order and ring operations. No field instance is assumed
during the construction. Division at zero uses the Lean convention.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length)
open Dissertation.SurdReview (Presents Between canonical canonical_presents prior_shorter)
open Dissertation.Phase2.Arithmetic (product product_uniform)

namespace Inverse
variable {x y : Surreal.{u}} {U : Set Surreal.{u}}

/-- Test one against every multiplication option using the earlier-input
steps. Only the x-coordinate has canonical options in this argument. -/
theorem product_brackets_one (hx : 0 < x) (cl : Closed x U)
    (hy : Between (trial x U) y) :
    Between (product (canonical x) (trial x U) x y) 1 := by
  constructor
  · rintro _ ⟨a,b,h,rfl⟩
    exact left_option hx cl hy (a := a) (b := b)
      (prior_shorter (h.elim (fun e => e.1.1) (fun e => e.1.1)))
      (h.imp (fun e => ⟨e.1.2,e.2⟩) (fun e => ⟨e.1.2,e.2⟩))
  · rintro _ ⟨a,b,h,rfl⟩
    exact right_option hx cl hy (a := a) (b := b)
      (prior_shorter (h.elim (fun e => e.1.1) (fun e => e.1.1)))
      (h.imp (fun e => ⟨e.1.2,e.2⟩) (fun e => ⟨e.1.2,e.2⟩))

theorem positive (x : Surreal.{u}) : 0 < x → ∃ y, x*y = 1 := by
  induction x using (InvImage.wf (@length.{u}) wellFounded_lt).induction with
  | h x ih =>
    intro hx
    obtain ⟨U,sm,h0,cl⟩ := candidates x ih
    obtain ⟨y,p,hy⟩ := trial_value hx sm h0
    have q := product_uniform (canonical_presents x) p
    exact ⟨y, positive_day_one (mul_pos hx hy) (q.2 1 (product_brackets_one hx cl p.1))⟩

theorem existence (x : Surreal.{u}) (h : x ≠ 0) : ∃! y, x*y = 1 := by
  have exists_inv : ∃ y, x*y = 1 := by
    rcases lt_or_gt_of_ne h with l|l
    · obtain ⟨y,e⟩ := positive (-x) (neg_pos.mpr l)
      exact ⟨-y,by rw [mul_neg,← neg_mul,e]⟩
    · exact positive x l
  obtain ⟨y,e⟩ := exists_inv
  exact ⟨y,e,fun _ k => mul_left_cancel₀ h (k.trans e.symm)⟩

open Classical in
def reciprocal (x : Surreal.{u}) :=
  if h : x ≠ 0 then (existence x h).exists.choose else 0

theorem cancel (x : Surreal.{u}) (h : x ≠ 0) : x * reciprocal x = 1 := by
  rw [reciprocal,dif_pos h]
  exact (existence x h).exists.choose_spec

theorem at_zero : reciprocal (0 : Surreal.{u}) = 0 := by simp [reciprocal]

end Inverse

scoped instance orderedField : LinearOrderedField Surreal.{u} where
  __ := inferInstanceAs (LinearOrderedCommRing Surreal.{u})
  inv := Inverse.reciprocal
  mul_inv_cancel := Inverse.cancel
  inv_zero := Inverse.at_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem div_cancel (x : Surreal.{u}) (h : x ≠ 0) : x / x = 1 := div_self h

end Dissertation.Phase2.Cuesta
