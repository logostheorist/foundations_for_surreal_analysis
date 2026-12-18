import SurrealAnalysis.Exponential.P2ExpShift

/-! For a bounded nonzero gap the two Taylor guards can be tightened
until the relative uncertainty is smaller than a prescribed option
error squared. This also covers infinitesimal gaps. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.GuardComparison Filter Cuesta
open scoped Dissertation.Phase2.Cuesta

variable {d w : Surreal.{u}}

theorem taylor_improve (ne : d ≠ 0) (m : w ∈ factors d) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      w + |d|^k * real c ≤ T d (2*n+1) := by
  rcases lt_or_gt_of_ne ne with h|h
  · have a := neg_pos.mpr h
    have v := (neg_factor a (a := w) (by simpa using m)).2
    simpa only [oddSum,neg_neg,abs_of_neg h] using v
  obtain ⟨j,rfl⟩ := pos_factor h m
  refine ⟨j+1,1/((j+1).factorial : ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [abs_of_pos h,map_div₀,map_one,map_natCast,← div_eq_mul_one_div]
  apply le_trans _ (T_mono h.le (show j+1 ≤ 2*n+1 by omega))
  rw [T_sum,T_sum,Finset.sum_range_succ (term d) (j+1)]
  exact le_rfl

theorem odd_guards (ne : d ≠ 0) (b : Bounded |d|) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      real c ≤ T d (2*n+1) ∧ T d (2*n+1) ∈ factors d := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_of_neg h] at b
    obtain ⟨c,p,t⟩ := lower_bound (neg_pos.mpr h) b
    refine ⟨c,p,?_⟩
    filter_upwards [odd_event t] with n hn
    have q := in_neg (neg_pos.mpr h) (n := n) ((real_pos p).trans hn)
    simpa only [oddSum,neg_neg] using And.intro hn.le q
  exact ⟨1,one_pos,Eventually.of_forall fun n =>
    ⟨by rw [map_one]; exact at_least_one h.le _,in_pos h _⟩⟩

theorem precision (ne : d ≠ 0) (b : Bounded |d|) (m : w ∈ factors d) :
    ∃ a ∈ factors d, ∃ v ∈ factors (-d), w < a ∧
      4*(1-a*v) < ((a-w)*v)^2 := by
  obtain ⟨k,c,p,t⟩ := taylor_improve ne m
  obtain ⟨_,_,f⟩ := odd_guards ne b
  obtain ⟨l,q,g⟩ := odd_guards (neg_ne_zero.mpr ne) (by rwa [abs_neg])
  have e := scaled_error (abs_pos.mpr ne) b
    (show |d|+|-d| ≤ |d|+|d| by rw [abs_neg]) (k*2)
    (show 0 < (c*l)^2/4 by positivity)
  obtain ⟨n,⟨a,⟨_,u⟩,⟨v,r⟩,z⟩⟩ := (t.and (f.and (g.and (odd_event e)))).exists
  have j := le_sub_iff_add_le'.mpr a
  have pos := mul_pos (pow_pos (abs_pos.mpr ne) k) (real_pos.{u} p)
  refine ⟨_,u,_,r,sub_pos.mp (pos.trans_le j),?_⟩
  rw [add_neg_cancel,T_zero,map_div₀,map_pow,map_mul,map_ofNat,pow_mul] at z
  have y := (neg_le_abs _).trans_lt z
  apply lt_of_lt_of_le _ (pow_le_pow_left (mul_nonneg pos.le (real_pos q).le)
    (mul_le_mul j v (real_pos q).le (pos.le.trans j)) 2)
  linarith only [y]

end Dissertation.Phase2.Compounds.Exponential
