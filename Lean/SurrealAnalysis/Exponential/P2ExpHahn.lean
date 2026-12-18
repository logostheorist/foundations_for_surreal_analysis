import SurrealAnalysis.Exponential.P2ExpBrackets

/-! Theorem 57 and the inverse formula on all Hahn series. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm.Series
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Dissertation.CutReview Cuesta Signs.Growth Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "W" => omegaMap
variable {x y z a b w : Surreal.{u}} {s : Series.{u}} {v : Ordinal.{u}}

variable {p : s.PureInput}

theorem transformed_prefix (h : earlier s p v) (e : E (s.partialSum v) = W a) :
    Extends (W ((s.pushG p).partialSum v)) (E (s.partialSum v)) := by
  rw [e]
  apply omega_prefix
  apply simplest ((s.pushG p).dyadic_recursion v)
  constructor
  · intro z k
    obtain ⟨i,q,l,t,rfl⟩ := frame_left (s := s.pushG p) k
    apply om_strict.lt_iff_lt.mp
    rw [← e,← mapped_point h i l q]
    exact exponential.2.1 ((prefix_bounds (s := s) i l q.value).1 t)
  intro z k
  obtain ⟨i,q,l,t,rfl⟩ := frame_right (s := s.pushG p) k
  apply om_strict.lt_iff_lt.mp
  rw [← e,← mapped_point h i l q]
  exact exponential.2.1 ((prefix_bounds (s := s) i l q.value).2 t)

theorem exp_prefix (h : earlier s p v) (e : E (s.partialSum v) = W a) :
    Extends (E (s.partialSum v)) (W ((s.pushG p).partialSum v)) := by
  have c := s.dyadic_recursion v
  obtain ⟨l,r⟩ := s.small_sides v (fun i => s.partialSum i.val)
  have u := solution _ _ c l r
  rw [← sides_eq c] at u
  apply simplest u
  constructor
  · rintro _ (rfl|⟨z,k,w,m,rfl⟩)
    · exact omega_pos _
    rcases k with k|k
    · exact (left_bound h e k).1 w m
    exact ((c.1.2 _ k).not_le (sub_pos.mp (large_factor_positive (right_bound h e k).2 m)).le).elim
  rintro _ ⟨z,k,w,m,rfl⟩
  rcases k with k|k
  · exact ((c.1.1 _ k).not_le (sub_pos.mp (large_factor_positive (left_bound h e k).2 m)).le).elim
  exact (lt_div_iff₀ m.1).mpr ((right_bound h e k).1 w m)

open Ordinal _root_.Order in
theorem exp_partial (s : Series.{u}) (p : s.PureInput) (v : Ordinal.{u}) (l : v ≤ s.size) :
    E (s.partialSum v) = W ((s.pushG p).partialSum v) := by
  induction v using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h v ih =>
    have h : earlier s p v := fun i k => ih i.val k i.property.le
    have t := Truncations.initial_trunc (s.initial_sum v) (s.initial_sum s.size) l
    obtain ⟨a,e⟩ := pure_power (Truncations.pure_downward t ((Truncations.pure_series s).mpr p))
    by_contra ne
    exact (prior_shorter (show Prior (E (s.partialSum v)) (W ((s.pushG p).partialSum v))
      from ⟨exp_prefix h e,ne⟩)).not_le (transformed_prefix h e).1

theorem exp_formula : ExpFormula.{u} := fun s p => exp_partial s p s.size le_rfl

theorem log_formula : LogFormula.{u} := exp_iff_log.mp exp_formula

end Dissertation.Phase2.NormalForm.Series
