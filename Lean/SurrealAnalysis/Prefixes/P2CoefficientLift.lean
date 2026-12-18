import SurrealAnalysis.Prefixes.P2PureBracket

/-! Fact 4 (17), (18), (23), §4.2 and Addendum 13. Discharge the
coefficient premise of TermLengths by two applications of the bracket lemma. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}

theorem positive_pair (est : ScaleEstimate d e) (a : Single d x) (b : Single e y)
    (p : 0 < x) (q : 0 < y) : Bound x y := by
  apply extend_positive a b p q
  intro m i hi
  apply Bound.swap
  have g : Single d (i*d.part m) := by simpa only [Int.cast_natCast] using Single.grid d m i
  apply extend_positive b g q (mul_pos (Nat.cast_pos.mpr hi) (d.part_pos _))
  intro n j hj
  exact (grid_product est i j m n hi hj).swap

theorem Single.abs (h : Single d x) : Single d |x| := by
  rcases le_total 0 x with l|l
  · rwa [abs_of_nonneg l]
  rw [abs_of_nonpos l]
  exact ⟨d.strict.simple_neg h.simple,domNeg h.dom⟩

theorem abs_length (x : Surreal.{u}) : length |x| = length x := by
  rcases le_total 0 x with l|l
  · rw [abs_of_nonneg l]
  rw [abs_of_nonpos l,length_neg]

theorem lift_coefficients : CoefficientLift.{u} := by
  intro d e est x y h k l m
  by_cases a : x = 0
  · rw [a]; exact Bound.zero_left _
  by_cases b : y = 0
  · rw [b]; exact (Bound.zero_left _).swap
  have t := positive_pair est (Single.abs ⟨h,k⟩) (Single.abs ⟨l,m⟩)
    (abs_pos.mpr a) (abs_pos.mpr b)
  unfold Bound at t
  rwa [← abs_mul,abs_length,abs_length,abs_length] at t

theorem item17 : Signs.Facts.LiftStatement.{u} := Signs.Facts.lift_iff.mpr lift_coefficients

theorem item18 (x y : Surreal.{u}) (r s : ℝ) :
    Signs.Facts.Inequality (omegaMap x * Cuesta.real r) (omegaMap y * Cuesta.real s) :=
  Signs.Facts.pair_product item17 x y r s

theorem pairs (x y : Surreal.{u}) : PairLength x y := pair_length lift_coefficients x y

theorem item23 (x y : Surreal.{u}) :
    length (x*y) ≤ omega0 ⨳ (length x ⨳ length x) ⨳ (length y ⨳ length y) :=
  weak_length (pairs x y)

theorem individual (x y : Surreal.{u}) (d : Scale.{u}) :
    rho (term (x*y) d) ≤ rho x ⨳ rho y := collected_bound (pairs x y) d

end Dissertation.Phase2.PureLengths
