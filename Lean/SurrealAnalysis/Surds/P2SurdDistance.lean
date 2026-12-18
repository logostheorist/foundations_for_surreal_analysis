import SurrealAnalysis.Prefixes.P2ProductPrefixes

/-! §4.2. Ordinal-valued distance and the case of equality of birthdays. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B060 (rho rho_neg length leading)
open Dissertation.SurdReview
open scoped NaturalOps

def distance (x y : Surreal.{u}) := rho (x-y)

theorem distance_zero (x y : Surreal.{u}) : distance x y = 0 ↔ x = y := by
  rw [distance,rho,leading_zero,Signs.length_eq_zero_iff,sub_eq_zero]

theorem distance_symm (x y : Surreal.{u}) : distance x y = distance y x := by
  rw [distance,distance,← neg_sub x y,rho_neg]

theorem distance_max (x y z : Surreal.{u}) :
    distance x z ≤ max (distance x y) (distance y z) := by
  simpa only [sub_add_sub_cancel,distance] using rho_add (x-y) (y-z)

theorem distance_translate (x y z : Surreal.{u}) :
    distance (x+z) (y+z) = distance x y := by
  rw [distance,distance,add_sub_add_right_eq_sub]

theorem exact_surd (x y : Surreal.{u}) (h : length (x*y) = length x ⨳ length y) :
    rho (x*y) = rho x ⨳ rho y := by
  unfold rho
  rw [h,leading_product]

end Dissertation.Phase2.Measures
