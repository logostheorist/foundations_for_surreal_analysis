import SurrealAnalysis.Exponential.P2ExpExistence
import SurrealAnalysis.NormalForms.P2CuestaDecomposition

/-! At a purely infinite input every canonical distance is infinite in
magnitude. Finite multiples of a positive Taylor factor can be absorbed
by increasing its degree, so the cut selects a monomial. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Dissertation.GuardComparison Finset Cuesta
open scoped Dissertation.Phase2.Cuesta

variable {x y a : Surreal.{u}}

theorem pure_gap (h : PurelyInfinite x) (p : Prior y x) : ¬ Dom (y-x) 1 := by
  intro m
  have q := unitScale.{u}.weak.simple x
  rw [pure_iff_trunc.mp h] at q
  apply (prior_shorter p).not_le
  apply q y
  change Dom (y-x) unitScale.val
  rwa [unit_val]

theorem large_factor_positive (g : ¬ Dom x 1) (m : a ∈ factors x) : 0 < x := by
  rcases lt_trichotomy x 0 with l|e|l
  · have v : a ∈ factors (- -x) := by simpa using m
    obtain ⟨⟨r,t⟩,_⟩ := neg_factor (neg_pos.mpr l) v
    have h := (Dom.of_le (show |-x| ≤ |real r| by
      rw [abs_of_pos (neg_pos.mpr l)]
      exact t.trans (le_abs_self _))).trans (real_dom r)
    exact (g (by simpa [Dom] using h)).elim
  · exact (g (e.symm ▸ Dom.zero _)).elim
  exact l

theorem infinite_factor_step (g : ¬ Dom x 1) (m : a ∈ factors x) (k : ℕ) :
    ∃ b ∈ factors x, a*k ≤ b := by
  have pos := large_factor_positive g m
  obtain ⟨n,rfl⟩ := pos_factor pos m
  refine ⟨_,in_pos pos (n+1),?_⟩
  rw [T_sum,T_sum,Finset.sum_mul,Finset.sum_range_succ' (fun i => term x i) (n+1)]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum ?_) (term_pos pos.le 0)
  intro i _
  have l : (k : Surreal.{u}) * ↑(i+1 : ℕ) ≤ x := by
    by_contra! h
    apply g
    exact ⟨k*(i+1),by rw [abs_of_pos pos,abs_one,mul_one,Nat.cast_mul]; exact h.le⟩
  rw [term,term,pow_succ,show F.{u} (i+1) = ↑(i+1 : ℕ) * F i by
    simp only [F,Nat.factorial_succ,Nat.cast_mul],div_mul_eq_mul_div,
    div_le_div_iff (F_pos i) (mul_pos (by positivity) (F_pos i))]
  calc
    _ = x^i * ((k : Surreal.{u}) * ↑(i+1 : ℕ)) * F i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l
      (pow_nonneg pos.le _)) (F_pos _).le

theorem pure_scale (h : PurelyInfinite x) : ∃ e : Scale.{u}, candidate x = e.val := by
  have c := canonical_good taylor_bounds x
  refine ⟨⟨candidate x,c.pos,?_⟩,rfl⟩
  intro z hz lo hi
  apply c.2 z
  constructor
  · rintro _ (rfl|⟨y,p,a,m,rfl⟩)
    · exact hz
    obtain ⟨k,hk⟩ := hi
    rw [abs_of_pos c.pos,abs_of_pos hz] at hk
    have g : ¬ Dom (x-y) 1 := by
      simpa only [Dom,abs_sub_comm x y] using pure_gap h (option_iff.mp p)
    obtain ⟨b,hb,l⟩ := infinite_factor_step g m k
    have q := (mul_le_mul_of_nonneg_left l (exponential.1 y).le).trans_lt
      (c.1.1 _ (.inr ⟨y,p,b,hb,rfl⟩))
    rw [← mul_assoc,mul_comm _ (k : Surreal.{u})] at q
    exact lt_of_mul_lt_mul_left (q.trans_le hk) (Nat.cast_nonneg _)
  · rintro _ ⟨y,p,a,m,rfl⟩
    obtain ⟨k,hk⟩ := lo
    rw [abs_of_pos hz,abs_of_pos c.pos] at hk
    obtain ⟨b,hb,l⟩ := infinite_factor_step (pure_gap h (option_iff.mp p)) m k
    apply (lt_div_iff₀ m.1).mpr
    refine (mul_le_mul_of_nonneg_right hk m.1.le).trans_lt ?_
    rw [mul_comm (k : Surreal.{u}),mul_assoc,mul_comm (k : Surreal.{u})]
    exact (mul_le_mul_of_nonneg_left l c.pos.le).trans_lt
      ((lt_div_iff₀ hb.1).mp (c.1.2 _ ⟨y,p,b,hb,rfl⟩))

theorem pure_power (h : PurelyInfinite x) : ∃ b, candidate x = omegaMap b := by
  obtain ⟨e,t⟩ := pure_scale h
  exact ⟨power e,t.trans (scale_value e).symm⟩

end Dissertation.Phase2.Compounds.Exponential
