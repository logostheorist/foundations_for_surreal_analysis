import Mathlib.Analysis.SpecificLimits.Normed
import SurrealAnalysis.Exponential.P2ExpRecursion

/-! Compare a triangular truncation with a rectangular product.
These finite estimates do not require bounded inputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.GuardComparison Finset
open scoped Dissertation.Phase2.Cuesta

def term (x : Surreal.{u}) (n : ℕ) := x^n / F n

variable {x y : Surreal.{u}}

theorem term_pos (h : 0 ≤ x) (n : ℕ) : 0 ≤ term x n :=
  div_nonneg (pow_nonneg h _) (F_pos n).le

theorem term_le (h : 0 ≤ x) (k : x ≤ y) (n : ℕ) : term x n ≤ term y n :=
  div_le_div_of_nonneg_right (pow_le_pow_left h k _) (F_pos n).le

theorem T_sum (x : Surreal.{u}) (n : ℕ) : T x n = ∑ i ∈ range (n+1), term x i := rfl

theorem T_mono (h : 0 ≤ x) {n m : ℕ} (d : n ≤ m) : T x n ≤ T x m :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ d)) (fun i _ _ => term_pos h i)

theorem T_le (h : 0 ≤ x) (k : x ≤ y) (n : ℕ) : T x n ≤ T y n :=
  sum_le_sum fun i _ => term_le h k i

theorem binomial (x y : Surreal.{u}) (n : ℕ) :
    term (x+y) n = ∑ i ∈ range (n+1), term x i * term y (n-i) := by
  unfold term
  rw [add_pow,sum_div]
  apply sum_congr rfl
  intro i hi
  have e : F n = (n.choose i : Surreal.{u}) * F i * F (n-i) := by
    unfold F
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial
      (Nat.le_of_lt_succ (mem_range.mp hi))).symm
  rw [div_mul_div_comm,div_eq_div_iff (F_pos _).ne' (mul_pos (F_pos _) (F_pos _)).ne',e]
  ring

theorem triangle (x y : Surreal.{u}) (n : ℕ) :
    T (x+y) n = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1-i), term x i * term y j := by
  rw [T_sum]
  simp_rw [binomial]
  exact sum_range_diag_flip _ (fun i j => term x i * term y j)

theorem rectangle (hx : 0 ≤ x) (hy : 0 ≤ y) (n m : ℕ) :
    T x n * T y m ≤ T (x+y) (n+m) := by
  rw [T_sum,T_sum,sum_mul_sum,triangle]
  apply le_trans (b := ∑ i ∈ range (n+1), ∑ j ∈ range (n+m+1-i), term x i * term y j)
  · apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => mul_nonneg (term_pos hx i) (term_pos hy j))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun i _ _ => sum_nonneg fun j _ => mul_nonneg (term_pos hx i) (term_pos hy j))

theorem triangle_le (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    T (x+y) n ≤ T x n * T y n := by
  rw [triangle,T_sum,T_sum,sum_mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun j _ _ => mul_nonneg (term_pos hx i) (term_pos hy j))

theorem error (x y : Surreal.{u}) (n : ℕ) :
    |T x n * T y n - T (x+y) n| ≤ T (|x|+|y|) (n+n) - T (|x|+|y|) n := by
  apply le_trans _ (sub_le_sub_right (rectangle (abs_nonneg x) (abs_nonneg y) n n) _)
  rw [T_sum,T_sum,sum_mul_sum,triangle,T_sum,T_sum,sum_mul_sum,triangle,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [sum_range_sub_sum_range (Nat.sub_le _ _),sum_range_sub_sum_range (Nat.sub_le _ _)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  simp only [term,abs_mul,abs_div,abs_pow,abs_of_pos (F_pos _)]
  exact le_rfl

end Dissertation.Phase2.Compounds.Exponential
