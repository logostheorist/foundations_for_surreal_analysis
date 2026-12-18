import SurrealAnalysis.Exponential.P2ExpScaleCuts

/-! Fact 5(5). Direct comparison of the cut exponential of a
monomial with the double omega map on the positive g recursion. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview
open Dissertation.GuardComparison Finset Cuesta Signs.Growth
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "W" => omegaMap
variable {x y z a b w : Surreal.{u}}

open Dissertation.B060 (length)

theorem scale_prefix (p : 0 < a) (ih : ScalesBefore a) :
    Extends (E (W a)) (W (W (g a))) := by
  obtain ⟨l,r⟩ := canonical_sets a
  obtain ⟨s,t⟩ := omega_small (canonical a)
  have e := solution _ _ (omega_canonical a) s t
  rw [← sides_eq (omega_canonical a)] at e
  apply simplest e
  constructor
  · rintro _ (rfl|⟨z,m,w,k,rfl⟩)
    · exact omega_pos _
    rcases m with m|m
    · linarith only [lower_square ih m,lower_factor p m k,sq_nonneg (E z-w)]
    have u := upper_size p m
    have j : ¬ Dom (W a-z) 1 := by simpa only [Dom,abs_sub_comm (W a) z] using u
    exact ((omega_canonical a).1.2 _ m).not_le (sub_pos.mp (large_factor_positive j k)).le |>.elim
  rintro _ ⟨z,m,w,k,rfl⟩
  rcases m with m|m
  · have u := large_gap p (lower_size p m).2
    have j : ¬ Dom (z-W a) 1 := by simpa only [Dom,abs_sub_comm z (W a)] using u
    exact ((omega_canonical a).1.1 _ m).not_le (sub_pos.mp (large_factor_positive j k)).le |>.elim
  rw [lt_div_iff₀ k.1]
  linarith only [upper_square p ih m,upper_factor p m k,sq_nonneg (W (W (g a))-w)]

open Ordinal _root_.Order in
theorem scale_law (a : Surreal.{u}) (p : 0 < a) :
    E (W a) = W (W (g a)) := by
  induction a using (InvImage.wf length wellFounded_lt).induction with
  | h a h =>
    have ih : ScalesBefore a := fun z t => h z (prior_shorter t)
    by_contra ne
    exact (prior_shorter (show Prior (E (W a)) (W (W (g a))) from
      ⟨scale_prefix p ih,ne⟩)).not_le (candidate_prefix p ih).1

theorem log_double_omega (x : Surreal.{u}) : logValue (W (W x)) = W (Signs.Growth.h x) :=
  NormalForm.Series.double_log scale_law x

end Dissertation.Phase2.Compounds.Exponential
