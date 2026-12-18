import SurrealAnalysis.Exponential.P2ExpConvolution
import SurrealAnalysis.NormalForms.P2CuestaReal

/-! A real majorant controls the finite convolution tail after extracting
an arbitrary fixed power of the argument. There is no surreal limit here. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.GuardComparison Finset Filter Cuesta
open scoped Dissertation.Phase2.Cuesta

variable {x y z : Surreal.{u}}

def Bounded (z : Surreal.{u}) := ∃ b : ℝ, z ≤ real b

theorem Bounded.mono (h : Bounded z) (l : y ≤ z) : Bounded y := by
  obtain ⟨b,p⟩ := h
  exact ⟨b,l.trans p⟩

theorem Bounded.add (h : Bounded x) (g : Bounded y) : Bounded (x+y) := by
  obtain ⟨b,p⟩ := h
  obtain ⟨c,q⟩ := g
  exact ⟨b+c,by rw [map_add]; exact add_le_add p q⟩

theorem real_pos {a : ℝ} (h : 0 < a) : 0 < real.{u} a :=
  (map_zero real).symm.trans_lt (real_strict h)

def partialSum (b : ℝ) (n : ℕ) := ∑ i ∈ range (n+1), b^i / (i.factorial : ℝ)

theorem lift_sum (b : ℝ) (n : ℕ) : T (real.{u} b) n = real (partialSum b n) := by
  simp [partialSum,T,map_sum,map_div₀]

theorem converges (b : ℝ) : ∃ c, Tendsto (partialSum b) atTop (nhds c) :=
  ⟨_,(Real.summable_pow_div_factorial b).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)⟩

theorem real_error (b ε : ℝ) (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, T (real.{u} b) (n+n) - T (real b) n < real ε := by
  obtain ⟨c,hc⟩ := converges b
  have g : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have u := (hc.comp g).sub hc
  rw [sub_self] at u
  filter_upwards [u.eventually (gt_mem_nhds h)] with n hn
  rw [lift_sum,lift_sum,← map_sub]
  exact real_strict hn

theorem majorant (h : 0 ≤ z) (g : z ≤ real b) (v : 1 ≤ b)
    (l : 0 ≤ x) (m : x ≤ z+z) {k n : ℕ} (d : k ≤ n) :
    T x (n+n) - T x n ≤ z^k * (T (real (b+b)) (n+n) - T (real (b+b)) n) := by
  have o : (1 : Surreal.{u}) ≤ real b := (map_one real).symm.trans_le (real_strict.monotone v)
  have s : n+1 ≤ n+n+1 := by omega
  rw [T_sum,T_sum,T_sum,T_sum,sum_range_sub_sum_range s,sum_range_sub_sum_range s,mul_sum]
  apply sum_le_sum
  intro i hi
  have a := (mem_filter.mp hi).2
  have j : k ≤ i := by omega
  apply (term_le l m i).trans
  unfold term
  rw [← mul_div_assoc,map_add,← two_mul,← two_mul,mul_pow,mul_pow,← mul_assoc,
    mul_comm (z^k),mul_assoc]
  apply div_le_div_of_nonneg_right _ (F_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    z^i = z^k*z^(i-k) := by rw [← pow_add,Nat.add_sub_of_le j]
    _ ≤ z^k*real b^i := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left h g _).trans (pow_le_pow_right₀ o (Nat.sub_le i k))) (pow_nonneg h _)

theorem scaled_error (h : 0 < z) (g : Bounded z) (m : |x|+|y| ≤ z+z)
    (k : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |T x n * T y n - T (x+y) n| < z^k * real ε := by
  obtain ⟨c,u⟩ := g
  let b := max c 1
  have v : z ≤ real b := u.trans (real_strict.monotone (le_max_left _ _))
  filter_upwards [eventually_ge_atTop k,real_error.{u} (b+b) ε e] with n d r
  exact ((error x y n).trans (majorant h.le v (le_max_right _ _)
    (add_nonneg (abs_nonneg _) (abs_nonneg _)) m d)).trans_lt
      (mul_lt_mul_of_pos_left r (pow_pos h _))

theorem lower_bound (h : 0 < x) (g : Bounded x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, real c < T (-x) n := by
  obtain ⟨b,u⟩ := g
  obtain ⟨a,v⟩ := converges b
  let M := max a 0 + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  have am : a < M := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  refine ⟨(1/2)/M,by positivity,?_⟩
  have m : |x| + |-x| ≤ x+x := by rw [abs_neg,abs_of_pos h]
  filter_upwards [v.eventually (gt_mem_nhds am),
    scaled_error h ⟨b,u⟩ m 0 (show (0:ℝ) < 1/2 by norm_num)] with n hv he
  have tx : T x n ≤ real M := (T_le h.le u n).trans (by rw [lift_sum]; exact (real_strict hv).le)
  have r : T (0 : Surreal.{u}) n = 1 := by
    clear hv he tx
    induction n with
    | zero => simp [T]
    | succ n ih => rw [T_sum,sum_range_succ,← T_sum,ih]; simp [term]
  rw [add_neg_cancel,r,pow_zero,one_mul,map_div₀,map_one,map_ofNat] at he
  have half : (1/2 : Surreal) < T x n * T (-x) n := by linarith only [(abs_lt.mp he).1]
  rw [map_div₀,map_div₀,map_one,map_ofNat,div_lt_iff₀ (real_pos hm),mul_comm]
  have p := zero_lt_one.trans_le (at_least_one h.le n)
  exact half.trans_le (mul_le_mul_of_nonneg_right tx
    (pos_of_mul_pos_right ((by norm_num : (0:Surreal) < 1/2).trans half) p.le).le)

end Dissertation.Phase2.Compounds.Exponential
