import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.Polynomial.Eval
import Mathlib.Tactic.NormNum

/-! B055. A polynomial identity survives evaluation in an ordered extension.
Pointwise inequalities on the original ring need not survive. -/
namespace Dissertation.B055
open Polynomial

variable {R K : Type*}

theorem image_nonneg [CommRing R] [LinearOrderedCommRing K] (f : R →+* K)
    {p : R} (hp : IsSumSq p) : 0 ≤ f p := by
  induction hp with
  | zero => rw [map_zero]
  | sq_add a s _ ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

theorem eval_nonneg [LinearOrderedCommRing R] {p : R[X]} (hp : IsSumSq p) (x : R) :
    0 ≤ p.eval x := image_nonneg (evalRingHom x) hp

noncomputable def integerPoly : ℤ[X] := X * (X - 1)

theorem integer_points (n : ℤ) : 0 ≤ integerPoly.eval n := by
  simp only [integerPoly, eval_mul, eval_sub, eval_X, eval_one]
  rcases le_or_gt n 0 with hn | hn
  · exact mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr (hn.trans zero_le_one))
  · exact mul_nonneg hn.le (sub_nonneg.mpr (Int.add_one_le_of_lt hn))

theorem rational_value : integerPoly.eval₂ (Int.castRingHom ℚ) (1/2) = -1/4 := by
  rw [integerPoly, eval₂_mul, eval₂_X, eval₂_sub, eval₂_X, eval₂_one]
  norm_num

theorem integer_not_sos : ¬ IsSumSq integerPoly := by
  intro h
  have bad : 0 ≤ integerPoly.eval₂ (Int.castRingHom ℚ) (1/2) :=
    image_nonneg (eval₂RingHom (Int.castRingHom ℚ) (1/2)) h
  rw [rational_value] at bad
  norm_num at bad

theorem counterexample :
    ∃ p : ℤ[X], (∀ n : ℤ, 0 ≤ p.eval n) ∧ ¬ IsSumSq p :=
  ⟨integerPoly, integer_points, integer_not_sos⟩

end Dissertation.B055
