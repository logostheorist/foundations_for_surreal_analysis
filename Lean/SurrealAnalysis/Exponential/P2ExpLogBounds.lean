import SurrealAnalysis.Exponential.P2ExpHahn
import SurrealAnalysis.Exponential.P2LogOmegaBounds
import SurrealAnalysis.Exponential.P2LogInfinite

noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Cuesta LogOmega
open scoped Dissertation.Phase2.Cuesta
local notation "W" => omegaMap
def H (x : Surreal.{u}) := logValue (W x)

theorem exp_H (x : Surreal.{u}) : candidate (H x) = W x := exp_log onto (omega_pos x)

theorem H_bounds {a b : Surreal.{u}} (l : a < b) : Bounds H a b := by
  have p : H a < H b := exponential.2.1.lt_iff_lt.mp (by
    rw [exp_H,exp_H]; exact Dissertation.CutReview.om_strict l)
  have h : Large (H b - H a) := by
    intro n
    by_contra! k
    have d := finite_shift (x := H b) (y := H a) ⟨n,by
      rw [abs_of_pos (sub_pos.mpr p),abs_one,mul_one]; exact k⟩
    rw [exp_H,exp_H,omega_dom] at d
    exact l.not_le d
  intro n
  refine ⟨by simpa using h (n+1),?_⟩
  have u := h.growth (n+1)
  rw [exp_H,exp_H,← show W (b-a) = W b / W a by
    rw [eq_div_iff (omega_pos a).ne',← omega_add,sub_add_cancel]] at u
  by_contra! k
  have t := (pow_le_pow_left (omega_pos _).le k (n+1)).trans_lt u
  rw [← omega_nsmul,nsmul_eq_mul,Nat.cast_succ,mul_div_cancel₀ _ (divisor n).ne'] at t
  exact lt_irrefl _ t

theorem H_small {a : Surreal.{u}} (p : 0 < a) (n : ℕ) : H a < gap a n := by
  have z : H (0 : Surreal.{u}) = 0 := by
    apply exponential.2.1.injective
    rw [exp_H,Dissertation.CutReview.om_zero,at_zero]
  simpa only [z,sub_zero] using (H_bounds p n).2

end Dissertation.Phase2.Compounds.Exponential
