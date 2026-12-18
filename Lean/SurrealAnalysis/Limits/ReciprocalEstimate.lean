import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Theorem 18 (B151). The exact two-tolerance estimate in an ordered field.
The lower bound is obtained before either reciprocal is used. -/
namespace Dissertation.Limits

theorem reciprocal_estimate {K : Type*} [LinearOrderedField K] {u l ε : K}
    (nz : l ≠ 0) (pos : 0 < ε)
    (first : |u - l| < |l| / 2) (second : |u - l| < l^2 * ε / 2) :
    |l| / 2 < |u| ∧ u ≠ 0 ∧ |1/u - 1/l| < ε := by
  have pl := abs_pos.mpr nz
  have lower : |l| / 2 < |u| := by
    have tri := abs_add (l - u) u
    rw [sub_add_cancel, abs_sub_comm] at tri
    linarith
  have pu := (half_pos pl).trans lower
  have nu := abs_pos.mp pu
  refine ⟨lower, nu, ?_⟩
  have eq : (1/u - 1/l) * u * l = l - u := by
    rw [sub_mul, div_mul_cancel₀ _ nu, sub_mul, one_mul, mul_right_comm,
      div_mul_cancel₀ _ nz, one_mul]
  have err := congrArg abs eq
  rw [abs_mul, abs_mul, abs_sub_comm l] at err
  have bound : |1/u - 1/l| * |u| * |l| < ε * |u| * |l| := by
    calc
      _ = |u - l| := err
      _ < l^2 * ε / 2 := second
      _ = ε * (|l| / 2) * |l| := by rw [← sq_abs l]; ring
      _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lower pos) pl
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right bound pl.le) pu.le

#print axioms reciprocal_estimate
end Dissertation.Limits
