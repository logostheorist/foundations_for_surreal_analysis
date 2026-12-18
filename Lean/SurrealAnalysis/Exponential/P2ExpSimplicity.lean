import SurrealAnalysis.Exponential.P2ExpReal
import SurrealAnalysis.Exponential.P2PositiveLog
import SurrealAnalysis.Initial.P2CuestaIntervals

/-! §6.3, Fact on simplicity. The integer 2 separates the images of
1 and 1/2. The two strict tangent inequalities suffice. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta Dissertation.SurdReview Dissertation.B025
open scoped Dissertation.Phase2.Cuesta

theorem across_two : candidate.{u} (1/2) < 2 ∧ 2 < candidate.{u} 1 := by
  have a := tangent (half_pos (zero_lt_one : (0 : Surreal.{u}) < 1)).ne'
  have b := tangent (zero_lt_one : (0 : Surreal.{u}) < 1).ne
  rw [at_zero,one_mul,sub_zero,one_add_one_eq_two] at b
  rw [at_zero,zero_sub,← sub_eq_add_neg,sub_half,← div_eq_mul_one_div] at a
  exact ⟨by simpa using (div_lt_iff₀ zero_lt_two).mp a,b⟩

theorem simplicity_failure :
    Prior (1 : Surreal.{u}) (1/2) ∧ ¬ Extends (candidate.{u} 1) (candidate (1/2)) := by
  refine ⟨prior_one (half_pos zero_lt_one) (half_lt_self zero_lt_one).ne,?_⟩
  intro h
  obtain ⟨l,r⟩ := across_two.{u}
  have v : Extends (2 : Surreal.{u}) (candidate 1) := by
    have t := Tree.nat_eq.{u} 2
    norm_num at t
    rw [← t]
    exact Tree.ordinal_prefix (t.trans_lt r).le
  exact l.not_le (prefix_lower ⟨v,r.ne⟩ r h).le

end Dissertation.Phase2.Compounds.Exponential
