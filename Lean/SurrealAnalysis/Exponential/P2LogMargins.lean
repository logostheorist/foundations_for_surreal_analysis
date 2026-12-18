import SurrealAnalysis.Exponential.P2LogFlat

/-! Strict margins for every retained Taylor factor at a bounded displacement. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta Filter Dissertation.GuardComparison
open scoped Dissertation.Phase2.Cuesta
variable {K : Subfield Surreal.{u}} {y z t d w : Surreal.{u}}

theorem room (ne : d ≠ 0) (hw : w ∈ factors d) :
    ∃ v ∈ factors d, ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ w + |d|^k * real c ≤ v := by
  rcases lt_or_gt_of_ne ne with h|h
  · have a := neg_pos.mpr h
    obtain ⟨_,k,c,p,g⟩ := neg_factor a (a := w) (by rwa [neg_neg])
    obtain ⟨n,l⟩ := g.exists
    have v := in_neg a ((add_pos_of_pos_of_nonneg hw.1 (mul_nonneg (pow_nonneg a.le k)
      (real_pos p).le)).trans_le l)
    rw [neg_neg] at v
    exact ⟨_,v,k,c,p,by rwa [abs_of_neg h]⟩
  obtain ⟨j,rfl⟩ := pos_factor h hw
  refine ⟨_,in_pos h (j+1),j+1,1/((j+1).factorial : ℝ),by positivity,?_⟩
  rw [abs_of_pos h,map_div₀,map_one,map_natCast,← div_eq_mul_one_div,T_sum,T_sum,
    Finset.sum_range_succ _ (j+1)]
  change _ ≤ _ + d^(j+1) / ((j+1).factorial : Surreal)
  exact le_rfl

theorem finite_factor (g : Bounded |d|) (hw : w ∈ factors d) : Bounded w := by
  rcases lt_trichotomy d 0 with h|rfl|h
  · have q := factor_cancel h.ne hw (in_pos (neg_pos.mpr h) 0)
    simp [T] at q
    exact ⟨1,by rw [map_one]; exact q.le⟩
  · obtain ⟨_,n,rfl⟩ := hw
    exact ⟨1,by rw [weight,if_pos le_rfl,T_zero,map_one]⟩
  obtain ⟨b,e⟩ := g
  obtain ⟨n,rfl⟩ := pos_factor h hw
  exact ⟨_,(T_le h.le ((le_abs_self _).trans e) n).trans_eq (lift_sum b n)⟩

theorem Match.margin (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y)
    (g : Bounded |d|) (e : |d| = |z-t|) (hw : w ∈ factors d) :
    ∃ v ∈ factors d, w < v * (1-|z-y|) := by
  have nz : t ≠ z := (lt_or_gt_of_ne ne).elim
    (fun l => (h.lower _ ht l).ne) (fun l => (h.upper _ ht l).ne')
  have nd : d ≠ 0 := fun k => nz (sub_eq_zero.mp (abs_eq_zero.mp
    (e.symm.trans (congrArg abs k |>.trans (abs_zero)) ))).symm
  obtain ⟨v,hv,n,c,p,u⟩ := room nd hw
  obtain ⟨b,l⟩ := finite_factor g hv
  have pb : 0 < b := real_strict.lt_iff_lt.mp ((map_zero real).trans_lt (hv.1.trans_le l))
  have m := h.flat ht ne (e ▸ g) n (div_pos p pb)
  rw [map_div₀,← mul_div_assoc,lt_div_iff₀ (real_pos pb)] at m
  rw [e] at u
  exact ⟨_,hv,by linarith only [u,(mul_le_mul_of_nonneg_left l (abs_nonneg (z-y))).trans_lt m]⟩

theorem Match.finite_left (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y) (bad : z ≠ y)
    (g : Bounded |z-t|) (hw : w ∈ factors (z-t)) : candidate t * w < candidate y := by
  obtain ⟨v,hv,l⟩ := h.margin ht ne g rfl hw
  have k := (lt_or_gt_of_ne ne).elim (fun a => (h.lower _ ht a).ne) (fun a => (h.upper _ ht a).ne')
  have e := bounds taylor_bounds k (canonical_good taylor_bounds _) (canonical_good taylor_bounds _) hv
  have u : 0 < 1-|z-y| := pos_of_mul_pos_right (hw.1.trans l) hv.1.le
  have s := (mul_lt_mul_of_pos_left l (exponential.1 t))
  rw [← mul_assoc] at s
  exact s.trans ((mul_lt_mul_of_pos_right e u).trans ((mul_le_mul_of_nonneg_left
    (show 1-|z-y| ≤ 1+(y-z) by linarith only [le_abs_self (z-y)]) (exponential.1 z).le).trans_lt
      (tangent bad)))

theorem Match.finite_right (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y) (bad : z ≠ y)
    (g : Bounded |t-z|) (hw : w ∈ factors (t-z)) : candidate y * w < candidate t := by
  obtain ⟨v,hv,l⟩ := h.margin ht ne g (abs_sub_comm _ _) hw
  have k := (lt_or_gt_of_ne ne).elim (fun a => (h.lower _ ht a).ne') (fun a => (h.upper _ ht a).ne)
  have e := bounds taylor_bounds k (canonical_good taylor_bounds _) (canonical_good taylor_bounds _) hv
  have s := mul_lt_mul_of_pos_left l (exponential.1 y)
  rw [mul_comm v,← mul_assoc] at s
  exact s.trans ((mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left
    (show 1-|z-y| ≤ 1+(z-y) by linarith only [neg_le_abs (z-y)]) (exponential.1 y).le).trans_lt
      (tangent bad.symm)) hv.1).trans e)

end Dissertation.Phase2.Compounds.Exponential
