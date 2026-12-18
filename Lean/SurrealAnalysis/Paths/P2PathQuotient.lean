import SurrealAnalysis.Paths.P2PathGrowth
import SurrealAnalysis.Exponential.P2ExpPureAdd

/-! Fact 9(4). A missing term detects the gap even when the
corresponding scale occurs with another coefficient. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Truncations Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
variable {x y z : Surreal.{u}}

theorem missing_dom (m : z ∈ terms x) (n : z ∉ terms y) : Dom z (y-x) := by
  obtain ⟨⟨e,h⟩,rfl⟩ := m
  apply (Scale.size_of_term x e).trans
  apply active_dom
  intro k
  have b := congrFun (Scale.term_add (y-x) x) e
  rw [sub_add_cancel,Pi.add_apply,k,zero_add] at b
  exact n ⟨⟨e,show Scale.term y e ≠ 0 by rwa [b]⟩,b⟩

theorem ell_order (a : x ≠ 0) (b : y ≠ 0) : ell x ≤ ell y ↔ Dom x y := by
  rw [ell_eq native_data a,ell_eq native_data b,ExpData.ell,ExpData.ell,
    native_data.shift_mono.le_iff_le,ind_le_ind a b]

theorem ell_mul (a : x ≠ 0) (b : y ≠ 0) : ell (x*y) = ell x + ell y := by
  rw [ell_eq native_data (mul_ne_zero a b),ell_eq native_data a,ell_eq native_data b]
  exact candidate_ell_mul a b

theorem ell_power (a : x ≠ 0) (n : ℕ) : ell (x^n) = n • ell x := by
  induction n with
  | zero =>
    have t := ell_mul (one_ne_zero (α := Surreal.{u})) one_ne_zero
    rw [one_mul] at t
    rw [pow_zero,zero_smul]
    exact (add_left_cancel ((add_zero _).trans t)).symm
  | succ n ih => rw [pow_succ,ell_mul (pow_ne_zero n a) a,ih,succ_nsmul]

theorem missing_power (a : x ≠ 0) (b : y ≠ 0) (l : Dom x y)
    (m : z ∈ terms (ell x)) (n : z ∉ terms (ell y)) (k : ℕ) :
    ¬ Dom (y/x) (z^k) := by
  have nz := term_ne m
  have h := ell_infinite m
  have u := sub_nonneg.mpr ((ell_order a b).mpr l)
  intro t
  have r := (ell_order (div_ne_zero b a) (pow_ne_zero k nz)).mpr t
  have e := ell_mul (div_ne_zero b a) a
  rw [div_mul_cancel₀ _ a] at e
  rw [← sub_eq_of_eq_add e,ell_power nz] at r
  apply log_small h
  apply (missing_dom m n).trans
  apply Dom.trans _ (ell_bound h)
  refine ⟨k,?_⟩
  rw [abs_of_nonneg u,nsmul_eq_mul] at *
  exact r.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _))

end Dissertation.Phase2.Paths
