import SurrealAnalysis.Exponential.P2ExpOdd

/-! Product and factorization estimates for the strict Taylor guards. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Filter Cuesta
open scoped Dissertation.Phase2.Cuesta
variable {x y a b c : Surreal.{u}}

theorem T_zero (n : ℕ) : T (0 : Surreal.{u}) n = 1 := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [T_sum,Finset.sum_range_succ,← T_sum,ih]; simp [term]

theorem cancel_pos (h : 0 < x) (ha : a ∈ factors x) (hb : b ∈ factors (-x)) : a*b < 1 := by
  obtain ⟨j,rfl⟩ := pos_factor h ha
  obtain ⟨g,k,r,hr,w⟩ := neg_factor h hb
  have d : |x| + |-x| ≤ x+x := by rw [abs_neg,abs_of_pos h]
  obtain ⟨n,u,v,l⟩ := (w.and ((odd_event (scaled_error h g d k hr)).and
    (odd_event (eventually_ge_atTop j)))).exists
  have e := (abs_lt.mp v).2
  rw [add_neg_cancel,T_zero] at e
  change T x (2*n+1) * oddSum x n - 1 < _ at e
  have t := T_mono h.le l
  have p := at_least_one h.le (2*n+1)
  have i := mul_le_mul_of_nonneg_left u (zero_le_one.trans p)
  rw [mul_add] at i
  have q := le_mul_of_one_le_left (mul_pos (pow_pos h k) (real_pos hr)).le p
  linarith only [e,i,q,mul_le_mul_of_nonneg_right t hb.1.le]

theorem split_neg (h : 0 < x) (l : 0 < y) (m : c ∈ factors (-(x+y))) :
    ∃ a ∈ factors (-x), ∃ b ∈ factors (-y), c ≤ a*b := by
  obtain ⟨g,k,r,hr,w⟩ := neg_factor (add_pos h l) m
  obtain ⟨s,hs,u⟩ := lower_bound h (g.mono (le_add_of_nonneg_right l.le))
  obtain ⟨t,ht,v⟩ := lower_bound l (g.mono (le_add_of_nonneg_left h.le))
  have d : |-x| + |-y| ≤ (x+y)+(x+y) := by
    rw [abs_neg,abs_neg,abs_of_pos h,abs_of_pos l]
    exact le_add_of_nonneg_left (add_pos h l).le
  obtain ⟨n,p,q,i,j⟩ := (w.and (odd_event ((scaled_error (add_pos h l) g d k hr).and
    (u.and v)))).exists
  refine ⟨_,in_neg h (n := n) ((real_pos hs).trans i),_,
    in_neg l (n := n) ((real_pos ht).trans j),?_⟩
  have e := (abs_lt.mp q).1
  rw [← neg_add] at e
  unfold oddSum at *
  linarith only [p,e]

theorem merge_neg_le (h : 0 < x) (l : 0 < y) (le : y ≤ x)
    (ha : a ∈ factors (-x)) (hb : b ∈ factors (-y)) :
    ∃ c ∈ factors (-(x+y)), a*b ≤ c := by
  obtain ⟨g,k,r,hr,w⟩ := neg_factor h ha
  obtain ⟨f,i,s,hs,v⟩ := neg_factor l hb
  obtain ⟨t,ht,u⟩ := lower_bound l f
  have d : |-x| + |-y| ≤ x+x := by
    rw [abs_neg,abs_neg,abs_of_pos h,abs_of_pos l]
    exact add_le_add le_rfl le
  obtain ⟨n,p,q,m,j⟩ := (w.and (v.and (odd_event ((scaled_error h g d k
    (mul_pos hr ht)).and u)))).exists
  have e := (abs_lt.mp m).2
  rw [← neg_add,map_mul,← mul_assoc] at e
  have eq : a*b ≤ oddSum (x+y) n := by
    have by' := (le_add_of_nonneg_right (mul_pos (pow_pos l i) (real_pos hs)).le).trans q
    have z := mul_le_mul_of_nonneg_right p ((real_pos ht).trans j).le
    rw [add_mul] at z
    have y' := mul_le_mul_of_nonneg_left j.le (mul_pos (pow_pos h k) (real_pos hr)).le
    have a' := mul_le_mul_of_nonneg_left by' ha.1.le
    unfold oddSum at *
    linarith only [e,z,y',a']
  exact ⟨_,in_neg (add_pos h l) ((mul_pos ha.1 hb.1).trans_le eq),eq⟩

theorem factor_split (d : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0))
    (m : c ∈ factors (x+y)) : ∃ a ∈ factors x, ∃ b ∈ factors y, c ≤ a*b := by
  rcases d with ⟨h,l⟩|⟨h,l⟩
  · obtain ⟨n,rfl⟩ := pos_factor (add_pos h l) m
    exact ⟨_,in_pos h n,_,in_pos l n,triangle_le h.le l.le n⟩
  simpa only [neg_neg] using split_neg (neg_pos.mpr h) (neg_pos.mpr l)
    (c := c) (by rwa [← neg_add,neg_neg])

theorem factor_cancel (h : x ≠ 0) (ha : a ∈ factors x) (hb : b ∈ factors (-x)) : a*b < 1 := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [mul_comm]
    exact cancel_pos (neg_pos.mpr h) hb (by rwa [neg_neg])
  exact cancel_pos h ha hb

end Dissertation.Phase2.Compounds.Exponential

namespace Dissertation.Phase2.Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
variable {x y a b : Surreal.{u}}

private theorem mixed (d : (0 < x+y ∧ 0 < -y) ∨ (x+y < 0 ∧ -y < 0))
    (ha : a ∈ factors x) (hb : b ∈ factors y) :
    ∃ c ∈ factors (x+y), a*b ≤ c := by
  obtain ⟨c,hc,w,hw,e⟩ := factor_split d (c := a) (by simpa using ha)
  have z : y ≠ 0 := by intro h; subst y; simp at d
  have g := factor_cancel z hb hw
  refine ⟨c,hc,(mul_le_mul_of_nonneg_right e hb.1.le).trans ?_⟩
  rw [mul_assoc,mul_comm w]
  exact mul_le_of_le_one_right hc.1.le g.le

private theorem one_factor (m : a ∈ factors (0 : Surreal.{u})) : a = 1 := by
  obtain ⟨_,n,rfl⟩ := m
  rw [weight,if_pos le_rfl,T_zero]

theorem factor_merge (ne : x+y ≠ 0) (ha : a ∈ factors x) (hb : b ∈ factors y) :
    ∃ c ∈ factors (x+y), a*b ≤ c := by
  by_cases hx : x = 0
  · subst x
    rw [zero_add,one_factor ha,one_mul]
    exact ⟨_,hb,le_rfl⟩
  by_cases hy : y = 0
  · subst y
    rw [add_zero,one_factor hb,mul_one]
    exact ⟨_,ha,le_rfl⟩
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with l|l
  · have p := neg_pos.mpr h
    have q := neg_pos.mpr l
    rcases le_total (-y) (-x) with d|d
    · simpa only [← neg_add,neg_neg] using merge_neg_le p q d
        (a := a) (b := b) (by rwa [neg_neg]) (by rwa [neg_neg])
    rw [add_comm,mul_comm]
    simpa only [← neg_add,neg_neg] using merge_neg_le q p d
      (a := b) (b := a) (by rwa [neg_neg]) (by rwa [neg_neg])
  · rcases lt_or_gt_of_ne ne with t|t
    · exact mixed (.inr ⟨t,neg_neg_of_pos l⟩) ha hb
    rw [add_comm,mul_comm]
    exact mixed (.inl ⟨by rwa [add_comm],neg_pos.mpr h⟩) hb ha
  · rcases lt_or_gt_of_ne ne with t|t
    · rw [add_comm,mul_comm]
      exact mixed (.inr ⟨by rwa [add_comm],neg_neg_of_pos h⟩) hb ha
    exact mixed (.inl ⟨t,neg_pos.mpr l⟩) ha hb
  obtain ⟨n,rfl⟩ := pos_factor h ha
  obtain ⟨m,rfl⟩ := pos_factor l hb
  exact ⟨_,in_pos (add_pos h l) (n+m),rectangle h.le l.le n m⟩

theorem taylor_bounds : TaylorBounds.{u} := ⟨factor_cancel,factor_merge,factor_split⟩

end Dissertation.Phase2.Compounds.Exponential
