import SurrealAnalysis.Runs.P2SignPlusAdd
import SurrealAnalysis.Majorants.Prefix

/-! The subsums theorem. The earlier finite and unbounded witnesses
count precisely the first two plus runs, including empty runs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Ordinal _root_.Order Pairs
open scoped NaturalOps

theorem gamma_one (x : Surreal.{u}) : Dissertation.B104.gammaOne x = gamma x 1 := by
  have h : Dissertation.B049.alpha x = middle (word x) 0 := by
    rw [initial_alpha,alpha,start_zero,sub_zero]
  have first : ordinalSum (alpha x) 1 = middle (word x) 0 := by
    rw [← h,← initial_gamma,gamma,Ordinal.succ_zero]
  rw [gamma,sum_succ,first]
  apply Dissertation.B104.runs (k := start (word x) (succ 0)) h (mid_le_end _ _)
  · intro i lo up
    rw [Word.sym,if_pos (up.trans_le (start_le _ _)),negative_run _ lo up]
    decide
  · rw [Word.sym]
    split
    next l => rw [end_plus _ l]; decide
    decide
  · intro i l
    rw [Ordinal.succ_zero]
    refine in_run (Ordinal.le_add_right _ _) ?_
    rw [middle_eq]
    exact add_lt_add_left l _
  rw [Ordinal.succ_zero,← middle_eq]
  exact after_run _ _

theorem subsums (x y : Surreal.{u}) (i : Ordinal.{u}) :
    gamma (x+y) 0 ≤ gamma x 0 ♯ gamma y 0 ∧
    gamma (x+y) i ≤ plusCount (x+y) ∧ plusCount (x+y) ≤ plusCount x ♯ plusCount y := by
  simp only [initial_gamma]
  exact ⟨Dissertation.B049.alpha_add x y,gamma_le_plusCount _ _,plus_add_le _ _⟩

theorem subsums_witness :
    ∃ a b : Surreal.{u}, 2*a = 1 ∧ 32*b = 23 ∧ 32*(a+b) = 39 ∧
      gamma a 1 = 1 ∧ gamma b 1 = 2 ∧ gamma (a+b) 1 = 4 ∧
      gamma a 1 ♯ gamma b 1 < gamma (a+b) 1 := by
  simpa only [gamma_one] using Dissertation.B104.finite_witness.{u}

theorem subsums_family (e : Ordinal.{u}) (h : 0 < e) :
    ∃ a b : Surreal.{u}, 0 < a ∧ 0 < b ∧ gamma a 1 = 1 ∧ gamma b 1 = 2 ∧
      gamma (a+b) 1 = 2 + e ∧ gamma (a+b) 0 = gamma a 0 ♯ gamma b 0 := by
  simpa only [initial_gamma,gamma_one] using Dissertation.B104.family e h

theorem subsums_unbounded (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) :
    ∃ a b : Surreal.{u}, 0 < a ∧ 0 < b ∧ gamma (a+b) 0 = gamma a 0 ♯ gamma b 0 ∧
      F (gamma a 1) (gamma b 1) < gamma (a+b) 1 := by
  simpa only [initial_gamma,gamma_one] using Dissertation.B104.no_bound F

end Dissertation.Phase2.Signs
