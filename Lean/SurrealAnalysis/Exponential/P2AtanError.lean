import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import SurrealAnalysis.Exponential.P2ExpReal

/-! Alternating arctangent remainders with a uniform estimate including 1.
Only real calculus is used here. -/
noncomputable section
namespace Dissertation.Phase2.Compounds.Atan
open Real

def poly {K : Type*} [LinearOrderedField K] (x : K) : ℕ → K
  | 0 => 0
  | n+1 => poly x n + (-1:K)^n * (x^(2*n+1) / ((2*n+1:ℕ):K))

def err (n : ℕ) (x : ℝ) := (-1:ℝ)^n * (arctan x - poly x n)

theorem diff (n : ℕ) (x : ℝ) :
    HasDerivAt (err n) (x^(2*n)/(1+x^2)) x := by
  induction n with
  | zero => rw [show err 0 = arctan by funext t; simp [err,poly]]; simpa using hasDerivAt_arctan x
  | succ n ih =>
    have e : err (n+1) = fun t => t^(2*n+1) / ((2*n+1:ℕ):ℝ) - err n t := by
      funext t
      unfold err
      rw [poly,pow_succ]
      have u : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      linear_combination (t^(2*n+1) / ((2*n+1:ℕ):ℝ)) * u
    rw [e]
    have v : HasDerivAt (fun t : ℝ => t^(2*n+1)/((2*n+1:ℕ):ℝ)) (x^(2*n)) x := by
      simpa only [Nat.add_sub_cancel,mul_div_cancel_left₀ _ (by positivity : ((2*n+1:ℕ):ℝ) ≠ 0)]
        using (hasDerivAt_pow (2*n+1) x).div_const ((2*n+1:ℕ):ℝ)
    convert v.sub ih using 1
    rw [Nat.mul_succ,pow_add]
    field_simp
    ring

theorem positive (n : ℕ) {x : ℝ} (h : 0 < x) : 0 < err n x := by
  have m : StrictMonoOn (err n) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (fun t _ => (diff n t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici,Set.mem_Ioi] at ht
    rw [(diff n t).deriv]
    positivity
  have z (k : ℕ) : poly (0:ℝ) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [poly,ih]
  have e : err n 0 = 0 := by simp [err,z]
  exact e.symm.trans_lt (m (Set.left_mem_Ici) h.le h)

theorem error_step (n : ℕ) (x : ℝ) :
    err n x + err (n+1) x = x^(2*n+1) / ((2*n+1:ℕ):ℝ) := by
  unfold err
  rw [poly,pow_succ]
  have u : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination (x^(2*n+1) / ((2*n+1:ℕ):ℝ)) * u

theorem error_bounds (n : ℕ) {x : ℝ} (h : 0 < x) (k : x ≤ 1) :
    let p := 2*n+1
    x^p / ((p:ℝ)*(p+2)) < err n x ∧ err n x < x^p / (p:ℝ) := by
  let p := 2*n+1
  have u := error_step n x
  have v := error_step (n+1) x
  change err n x + _ = x^p / (p:ℝ) at u
  rw [show 2*(n+1)+1 = p+2 by unfold p; omega,Nat.cast_add,Nat.cast_ofNat] at v
  have s := div_le_div_of_nonneg_right (pow_le_pow_of_le_one h.le k (Nat.le_add_right p 2))
    (show 0 ≤ (p:ℝ)+2 by positivity)
  have r : x^p / ((p:ℝ)*(p+2)) ≤ x^p/(p:ℝ) - x^p/((p:ℝ)+2) := by
    field_simp
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [pow_pos h p]
  exact ⟨by linarith only [r,s,u,v,positive (n+2) h],by linarith only [u,positive (n+1) h]⟩

end Dissertation.Phase2.Compounds.Atan
