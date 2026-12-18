import SurrealAnalysis.Surds.P2OmegaTail
import Mathlib.Data.Real.Pi.Irrational

/-! The literal final term in the second example in §4.2. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.Phase2.Cuesta Ordinal
open Dissertation.B060 (length)

theorem pi_nondyadic : ¬dyadic Real.pi := by
  rintro ⟨n,k,h⟩
  apply (irrational_iff_ne_rational _).mp irrational_pi k ((2:ℤ)^n)
  push_cast
  exact (eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)).mpr h

theorem pi_tail :
    length (toSurreal omega0 * 2 + real.{u} Real.pi) = omega0 * 3 := by
  rw [omega_tail _ pi_nondyadic]
  rw [show (3:Ordinal.{u}) = 1+1+1 by norm_num,mul_add,mul_add,mul_one]

end Dissertation.Phase2.Measures
