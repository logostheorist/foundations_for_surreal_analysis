import SurrealAnalysis.Atomic.P2SignAtomicMonomial

/-! The ordinal successor law for lambda. The proof only requires the
positive monomial formula. No successor identity or rank value is an
input. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Dissertation.B025 (Extends Separated stage_small small_value simplest canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
local notation "ι" => Ordinal.toSurreal
variable {e l : Unary.{u}} {x y z : Surreal.{u}}
open Dissertation.GroundDiagram (ordinal_power)
open Dissertation.CutReview (om_strict om_zero)
open Cuesta (omega_pos)
open Growth (Window positive_emb window_iff g_ordinal_value)

theorem below_succ (a : Ordinal.{u}) (p : Prior x (ι (succ a))) : x ≤ ι a := by
  have t := (prior_shorter p).trans_eq (length_ordinal _)
  exact (le_length x).trans (toSurreal.monotone (le_of_lt_succ t))

theorem at_limit {a : Ordinal.{u}} (h : Window (omega0 ^ a)) :
    omega0 ^ (omega0 ^ a) = omega0 ^ a := by
  rcases (Ordinal.zero_le a).eq_or_lt with rfl|p
  · obtain ⟨d,t,_⟩ := h
    rw [opow_zero] at t
    exact False.elim ((one_lt_phi zero_lt_one _).not_le t)
  have u := isLimit_opow_left isLimit_omega0 p.ne'
  obtain ⟨d,_|n,t⟩ := window_iff.mp h
  · rw [Nat.cast_zero,add_zero] at t
    rw [← t,eps_omega_fixed]
  rw [Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ] at t
  exact False.elim ((u.succ_lt ((lt_succ _).trans_eq t)).ne t)

namespace Inputs
variable (s : Inputs e l)

theorem upper_succ (a : Ordinal.{u}) :
    s.lambda (ι (succ a)) ≤ e (s.lambda (ι a)) := by
  have w := s.levels.good (ι (succ a))
  have b : Between (s.levels.cut s.lambda (canonical (ι (succ a)))) (e (s.lambda (ι a))) := by
    constructor
    · rintro _ (⟨n,rfl⟩|⟨z,r,i,rfl⟩)
      · exact s.levels.lower_base (s.large_exp (s.levels.large _)) _
      exact (s.levels.mono i _ _ (s.levels.large _) (s.levels.large _)
        (s.levels.strict.monotone (below_succ a r.1))).trans_lt
          (s.exp_far (s.levels.large _) i)
    rintro _ ⟨z,r,_⟩
    exact False.elim (no_right _ _ r)
  have t := (le_length _).trans (toSurreal.monotone (w.2 _ b))
  obtain ⟨c,k⟩ := s.lambda_ord a
  change s.lambda (ι (succ a)) ≤ ι (length (e (s.lambda (ι a)))) at t
  rw [k,ordinal_power,ordinal_power,s.expScale.formula _ (opow_pos _ omega0_pos),
    length_ordinal] at t
  rw [k,ordinal_power,ordinal_power,s.expScale.formula _ (opow_pos _ omega0_pos)]
  exact t

theorem lower_succ (a : Ordinal.{u}) :
    e (s.lambda (ι a)) ≤ s.lambda (ι (succ a)) := by
  induction a using Ordinal.induction with
  | h a ih =>
    obtain ⟨b,u⟩ := s.lambda_ord a
    obtain ⟨d,v⟩ := s.lambda_ord (succ a)
    rw [ordinal_power] at u
    have w := s.levels.spaced (toSurreal.strictMono (lt_succ a))
    have q := s.levels.strict (toSurreal.strictMono (lt_succ a))
    change s.lambda (ι a) < s.lambda (ι (succ a)) at q
    rw [u,v] at q
    have pd : 0 < d := by
      by_contra! bad
      have y := s.levels.strict.monotone (Dissertation.B049.nonneg a)
      change s.lambda 0 ≤ s.lambda (ι a) at y
      rw [s.l_zero,u] at y
      rw [le_antisymm bad (Ordinal.zero_le _),ordinal_power 0,opow_zero,ordinal_power 1,opow_one] at q
      exact q.not_le y
    have high : omega0 ^ b ≤ d := by
      by_contra! t
      have large := scale_large (positive_emb pd)
      obtain ⟨i,m⟩ := s.levels.member_ordinal (by rw [← ordinal_power]; exact large)
      rw [← ordinal_power] at m
      have short := s.levels.representatives.simple _ _ m
      have j : s.lambda (ι i) ≤ omegaMap (ι d) := by
        rw [ordinal_power] at short ⊢
        exact (le_length _).trans (toSurreal.monotone
          ((show length (s.lambda (ι i)) ≤ length (ι (omega0 ^ d)) from short.1).trans_eq
            (length_ordinal _)))
      have r : i < a := toSurreal.lt_iff_lt.mp (s.levels.strict.lt_iff_lt.mp
        (j.trans_lt ((om_strict (toSurreal.strictMono t)).trans_eq u.symm)))
      have z := (ih i r).trans (s.levels.strict.monotone (toSurreal.monotone (succ_le_of_lt r)))
      have ey : s.lambda (ι (succ a)) ≤ e (omegaMap (ι d)) := by
        rw [v,s.scale _ (positive_emb pd)]
        exact om_strict.monotone (om_strict.monotone
          (Growth.g_lower (by rw [← emb_unit]; exact toSurreal.monotone (one_le_iff_pos.mpr pd))))
      obtain ⟨k,l⟩ := s.reaches_raise m.2.2
      exact (w k).not_le ((ey.trans l).trans (s.levels.mono k _ _
        (s.large_exp (s.levels.large _)) (s.levels.large _) z))
    rw [u,v,s.scale _ (positive_emb (opow_pos _ omega0_pos))]
    apply om_strict.monotone
    apply om_strict.monotone
    rcases high.eq_or_lt with eq|lt
    · have r : ¬ Window (omega0 ^ b) := by
        intro r
        rw [← eq] at q
        conv at q => rhs; arg 1; rw [ordinal_power,at_limit r]
        exact lt_irrefl _ q
      rw [Growth.no_shift (opow_pos _ omega0_pos) r,eq]
    exact (Dissertation.GuardComparison.g_bound Growth.g_ordinal _ (positive_emb
      (opow_pos _ omega0_pos))).trans
        (by rw [← emb_succ]; exact toSurreal.monotone (succ_le_of_lt lt))

theorem lambda_succ (a : Ordinal.{u}) :
    s.lambda (ι (succ a)) = e (s.lambda (ι a)) :=
  le_antisymm (s.upper_succ a) (s.lower_succ a)

theorem lambda_bounds : Bounds s.lambda :=
  ⟨l_budget s.analytic s.l_logs s.l_cut,growth s.expScale (l_ordinal s.l_cut)
    s.levels.strict s.l_zero s.lower_succ⟩

theorem lambda_rank : Calibrated s.lambda := s.lambda_bounds.calibration

theorem lambda_finite (n : ℕ) : s.lambda (low n) = e^[n] (ι omega0) := by
  induction n with
  | zero => rw [low_zero,s.l_zero]; rfl
  | succ n ih =>
    change s.lambda (ι ((n+1 : ℕ) : Ordinal.{u})) = _
    rw [Nat.cast_succ,Ordinal.add_one_eq_succ,s.lambda_succ,Function.iterate_succ_apply']
    exact congrArg e ih

theorem lambda_omega : s.lambda (ι omega0) = ι (eps 0) := by
  have upper : length (s.lambda (ι omega0)) ≤ eps 0 := by
    apply s.lambda_bounds.upper
    intro y hy
    obtain ⟨n,hn⟩ := lt_omega0.mp ((prior_shorter hy).trans_eq (length_ordinal _))
    have eq : y = low n := (prior_ordinal hy).trans (congrArg (fun i => ι i) hn)
    rw [eq,s.lambda_finite]
    exact exp_iter s.analytic 0 _ _ ((length_ordinal _).trans_lt (omega_lt_eps _))
  have lower := s.lambda_bounds.lower.epsilon 0
  rw [blockIndex,opow_zero,opow_one] at lower
  exact (l_ordinal s.l_cut omega0).trans (congrArg ι (upper.antisymm lower))

end Inputs
end Dissertation.Phase2.Signs.Atomic
