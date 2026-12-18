import SurrealAnalysis.Exponential.P2ExpRelative

/-! Normalized Conway corners for arbitrary exponential inputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
variable {r a b g h : Surreal.{u}}

theorem between_squares (p : 0 ≤ g) (q : 0 ≤ h)
    (u : r < g^2) (v : r < h^2) : r < g*h := by
  rcases le_total g h with l|l
  · exact u.trans_le (by rw [sq]; exact mul_le_mul_of_nonneg_left l p)
  exact v.trans_le (by rw [sq]; exact mul_le_mul_of_nonneg_right l q)

theorem Low.square (m : Low r a) : 1-r < (1-a)^2 := by
  rcases m.2.2 with ⟨i,_⟩|i
  · linarith only [i,sq_nonneg a]
  linarith only [i,neg_le_abs (r-1),abs_nonneg (r-1)]

theorem reciprocal_gap (p : 1 < b) :
    0 ≤ 1-1/b ∧ 1-1/b ≤ 1 ∧ 1-1/b ≤ b-1 := by
  have q : 0 < b := zero_lt_one.trans p
  refine ⟨sub_nonneg.mpr ((div_le_one q).mpr p.le),sub_le_self _ (by positivity),?_⟩
  rw [sub_le_comm,le_div_iff₀ q]
  linarith only [sq_nonneg (b-1)]

theorem High.square (m : High r b) (p : 0 < r) : 1-r < (b-1)^2 := by
  rcases m.2 with ⟨_,i⟩|i
  · nlinarith only [p,i,sq_nonneg (b-2)]
  obtain ⟨q,_,t⟩ := reciprocal_gap m.1
  exact lt_of_lt_of_le (by linarith only [i,neg_le_abs (r-1),abs_nonneg (r-1)])
    (pow_le_pow_left q t 2)

theorem mixed_bound (l : Low r a) (u : High r b) : r-1 < (1-a)*(b-1) := by
  obtain ⟨q,s,t⟩ := reciprocal_gap u.1
  have j := sub_nonneg.mpr l.2.1.le
  have k := sub_nonneg.mpr u.1.le
  have w := le_abs_self (r-1)
  rcases l.2.2 with ⟨_,i⟩|i <;> rcases u.2 with ⟨v,c⟩|v
  · linarith only [v,mul_lt_mul_of_pos_right i (sub_pos.mpr u.1)]
  · linarith only [v,w,mul_le_mul_of_nonneg_right i.le k,mul_le_mul_of_nonneg_left s q,t]
  · linarith only [i,w,abs_nonneg (r-1),mul_le_mul_of_nonneg_left (show 1-a ≤ b-1 by linarith [l.1]) j]
  apply between_squares j k
  · linarith only [i,w,abs_nonneg (r-1)]
  linarith only [v,w,abs_nonneg (r-1),pow_le_pow_left q t 2]

end Dissertation.Phase2.Compounds.Exponential
