import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SurrealAnalysis.Exponential.P2ExpExistence
import SurrealAnalysis.NormalForms.P2CuestaScaling
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Agreement on the real copy. Real convergence can identify the candidate
only after simplicity shows that its value is itself real. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B025 Dissertation.SurdReview
open Filter Cuesta
open scoped Dissertation.Phase2.Cuesta

theorem at_zero : candidate.{u} 0 = 1 := by
  have g := canonical_good taylor_bounds.{u} 0
  have p : Between (sides candidate 0 (canonical 0)) (1 : Surreal.{u}) := by
    have no (y : Surreal.{u}) (h : y ∈ (canonical 0).L ∪ (canonical 0).R) : False := by
      have z := prior_shorter (option_iff.mp h)
      rw [Dissertation.B060.length_zero] at z
      exact not_lt_of_ge (Ordinal.zero_le _) z
    constructor
    · rintro _ (rfl|⟨y,h,_⟩)
      · exact zero_lt_one
      exact (no y h).elim
    rintro _ ⟨y,h,_⟩
    exact (no y h).elim
  by_contra ne
  exact (prior_shorter (prior_one g.pos ne)).not_le (g.2 _ p)

theorem tends (a : ℝ) :
    Tendsto (fun n : ℕ => partialSum a (2*n+1)) atTop (nhds (Real.exp a)) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact ((Real.summable_pow_div_factorial a).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).comp (tendsto_atTop_mono (f := id)
      (g := fun n : ℕ => 2*n+1) (fun n => by simp only [id]; omega) tendsto_id)

theorem factor_real {a : ℝ} (ha : a ≠ 0) {w : Surreal.{u}} (m : w ∈ factors (real a)) :
    w < real (Real.exp a) := by
  have step (n : ℕ) (h : w < T (real a) (2*n+1))
      (k : ∀ j ≥ n, T (real a) (2*n+1) ≤ T (real a) (2*j+1)) : w < real (Real.exp a) := by
    apply h.trans_le
    rw [lift_sum,real_strict.le_iff_le]
    apply ge_of_tendsto (tends a)
    filter_upwards [eventually_ge_atTop n] with j hj
    have v := k j hj
    rwa [lift_sum,lift_sum,real_strict.le_iff_le] at v
  rcases lt_or_gt_of_ne ha with h|h
  · have p := real_pos.{u} (neg_pos.mpr h)
    rw [map_neg] at p
    obtain ⟨_,k,c,hc,v⟩ := neg_factor p (a := w) (by rwa [neg_neg])
    obtain ⟨n,d⟩ := v.exists
    have z := (lt_add_of_pos_right w (mul_pos (pow_pos p k) (real_pos hc))).trans_le d
    have q := fun j hj => odd_mono p (m.1.trans z) (m := j) hj
    unfold oddSum at z q
    rw [neg_neg] at z q
    exact step n z q
  have p := real_pos.{u} h
  obtain ⟨j,rfl⟩ := pos_factor p m
  apply step j
  · apply lt_of_lt_of_le _ (T_mono p.le (show j+1 ≤ 2*j+1 by omega))
    rw [T_sum,T_sum,Finset.sum_range_succ _ (j+1)]
    exact lt_add_of_pos_right _ (div_pos (pow_pos p _) (Dissertation.GuardComparison.F_pos _))
  exact fun _ _ => T_mono p.le (by omega)

private theorem real_step {a b : ℝ} (h : b ≠ a) {w : Surreal.{u}}
    (m : w ∈ factors (real a - real b)) : real (Real.exp b) * w < real (Real.exp a) := by
  rw [← map_sub] at m
  have q := factor_real (sub_ne_zero.mpr (Ne.symm h)) m
  rw [Real.exp_sub,map_div₀,lt_div_iff₀ (real_pos (Real.exp_pos _)),mul_comm] at q
  exact q

private theorem below {a b : ℝ} (h : a ≠ 0)
    (g : ∀ w ∈ factors (real.{u} a), w < real b) : Real.exp a ≤ b := by
  apply le_of_tendsto (tends a)
  filter_upwards [(tends a).eventually (lt_mem_nhds (Real.exp_pos _))] with n p
  have v : T (real.{u} a) (2*n+1) ∈ factors (real a) := by
    rcases lt_or_gt_of_ne h with l|l
    · have u := real_pos.{u} (neg_pos.mpr l)
      rw [map_neg] at u
      exact ⟨by rw [lift_sum]; exact real_pos p,n,(if_neg (neg_pos.mp u).not_le).symm⟩
    exact in_pos (real_pos l) _
  have q := (g _ v).le
  rwa [lift_sum,real_strict.le_iff_le] at q

open Ordinal _root_.Order in
theorem on_real (r : ℝ) : candidate (real.{u} r) = real (Real.exp r) := by
  induction r using (InvImage.wf (fun r => Dissertation.B060.length (real.{u} r)) wellFounded_lt).induction with
  | h r ih =>
    by_cases hr : r = 0
    · rw [hr,map_zero,at_zero,Real.exp_zero,map_one]
    have g := canonical_good taylor_bounds.{u}
    have between : Between (sides candidate (real r) (canonical (real r)))
        (real.{u} (Real.exp r)) := by
      constructor
      · rintro _ (rfl|⟨y,h,w,m,rfl⟩)
        · exact real_pos (Real.exp_pos _)
        have k := option_iff.mp h
        obtain ⟨s,_,rfl⟩ := real_option k
        rw [ih s (prior_shorter k)]
        exact real_step (fun e => k.2 (congrArg real e)) m
      rintro _ ⟨y,h,w,m,rfl⟩
      have k := option_iff.mp h
      obtain ⟨s,_,rfl⟩ := real_option k
      rw [ih s (prior_shorter k),lt_div_iff₀ m.1]
      exact real_step (fun e => k.2 (congrArg real e.symm)) m
    by_contra ne
    obtain ⟨s,_,e⟩ := real_option ⟨simplest (g _) between,ne⟩
    have nz : real.{u} r ≠ 0 := (map_ne_zero_iff real real.injective).mpr hr
    have l : Real.exp r ≤ s := by
      apply below.{u} hr
      intro w m
      have v := bounds taylor_bounds (Ne.symm nz) (g _) (g _) (a := w) (by rwa [_root_.sub_zero])
      rwa [at_zero,one_mul,e] at v
    have u : Real.exp (-r) ≤ s⁻¹ := by
      apply below.{u} (neg_ne_zero.mpr hr)
      intro w m
      have v := bounds taylor_bounds nz (g _) (g _) (a := w) (by rwa [_root_.zero_sub,← map_neg])
      rw [e,at_zero,mul_comm] at v
      rw [map_inv₀,← one_div,lt_div_iff₀ (real_pos ((Real.exp_pos _).trans_le l))]
      exact v
    rw [Real.exp_neg,inv_le_inv₀ (Real.exp_pos _) ((Real.exp_pos _).trans_le l)] at u
    exact ne (e.trans (congrArg real (le_antisymm u l)))

theorem real_preimage (r : ℝ) (h : 0 < r) :
    ∃! x : Surreal.{u}, candidate x = real r := by
  have e : candidate (real.{u} (Real.log r)) = real r := by rw [on_real,Real.exp_log h]
  exact ⟨_,e,fun _ k => exponential.2.1.injective (k.trans e.symm)⟩

end Dissertation.Phase2.Compounds.Exponential
