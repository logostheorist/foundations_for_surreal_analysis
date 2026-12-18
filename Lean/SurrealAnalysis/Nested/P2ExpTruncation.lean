import SurrealAnalysis.Exponential.P2ExpPure
import SurrealAnalysis.Nested.P2Truncations

/-! Theorem 7 directly from the canonical exponential cut. A truncation
leaves every canonical distance unchanged up to a relatively small error. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Dissertation.B025
open Dissertation.GuardComparison Finset Cuesta NormalForm
open scoped Dissertation.Phase2.Cuesta

variable {x y z a : Surreal.{u}}

theorem large_factor_compare (g : ¬ Dom x 1) (d : x ≤ 2*y) (m : a ∈ factors x) :
    ∃ b ∈ factors y, a ≤ b := by
  have h := large_factor_positive g m
  have hy : 0 < y := by linarith
  obtain ⟨n,rfl⟩ := pos_factor h m
  refine ⟨_,in_pos hy (n+1),?_⟩
  rw [T_sum,T_sum,Finset.sum_range_succ' (fun i => term y i) (n+1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) (term_pos hy.le 0)
  intro i _
  have l : (2 : Surreal.{u})^i * ↑(i+1 : ℕ) ≤ y := by
    by_contra! k
    apply g
    refine ⟨2*(2^i*(i+1)),?_⟩
    rw [abs_of_pos h,abs_one,mul_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact d.trans (mul_le_mul_of_nonneg_left k.le zero_le_two)
  rw [term,term,pow_succ,show F.{u} (i+1) = ↑(i+1 : ℕ) * F i by
    simp only [F,Nat.factorial_succ,Nat.cast_mul],
    div_le_div_iff (F_pos i) (mul_pos (by positivity) (F_pos i))]
  calc
    _ ≤ (2*y)^i * (↑(i+1 : ℕ) * F i) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left h.le d i) (by have := F_pos.{u} i; positivity)
    _ = y^i * (2^i * ↑(i+1 : ℕ)) * F i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
      (pow_nonneg hy.le _)) (F_pos _).le

theorem trunc_gap (t : Truncation x y) (p : Prior z x) :
    2 * |x-y| < |x-z| := by
  obtain ⟨e,rfl⟩ := t
  have c : Dom (e.weak.trunc y - y) e.val := e.weak.close y
  by_contra! h
  apply (prior_shorter p).not_le
  apply e.weak.simple y z
  apply Dom.trans _ (c.add c)
  apply Dom.of_le
  rw [abs_sub_comm z,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:Surreal.{u}) < 2)]
  exact h

theorem exp_truncation (t : Truncation x y) (p : PurelyInfinite y) :
    Extends (candidate x) (candidate y) := by
  have q := Truncations.pure_downward t p
  have neq (z) (k : Prior z x) : z ≠ y := by
    rintro rfl
    have f := trunc_gap t k
    linarith [abs_nonneg (x-z)]
  apply simplest (canonical_good taylor_bounds x)
  constructor
  · rintro _ (rfl|⟨z,k,a,m,rfl⟩)
    · exact exponential.1 _
    have i := option_iff.mp k
    have g : ¬ Dom (x-z) 1 := by
      simpa only [Dom,abs_sub_comm x z] using pure_gap q i
    have f := trunc_gap t i
    rw [abs_of_pos (large_factor_positive g m)] at f
    obtain ⟨b,hb,v⟩ := large_factor_compare g (y := y-z) (by linarith [le_abs_self (x-y)]) m
    exact (mul_le_mul_of_nonneg_left v (exponential.1 z).le).trans_lt
      (bounds taylor_bounds (neq z i) (canonical_good taylor_bounds z)
        (canonical_good taylor_bounds y) hb)
  rintro _ ⟨z,k,a,m,rfl⟩
  have i := option_iff.mp k
  have g := pure_gap q i
  have f := trunc_gap t i
  rw [abs_sub_comm x z,abs_of_pos (large_factor_positive g m)] at f
  obtain ⟨b,hb,v⟩ := large_factor_compare g (y := z-y) (by linarith [neg_le_abs (x-y)]) m
  exact (lt_div_iff₀ m.1).mpr ((mul_le_mul_of_nonneg_left v (exponential.1 y).le).trans_lt
    (bounds taylor_bounds (neq z i).symm (canonical_good taylor_bounds y)
      (canonical_good taylor_bounds z) hb))

end Dissertation.Phase2.Compounds.Exponential
