import SurrealAnalysis.Exponential.P2ExpMonomials
import SurrealAnalysis.Nested.P2NestedLeast
import SurrealAnalysis.Nested.P2NestedTranslation
import SurrealAnalysis.Nested.P2TermRank

/-! Fact 2 for the cut exponential. These conclusions do not use a rank. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.SurdReview Dissertation.Nested
open Compounds.Exponential Cuesta NormalForm
open Selectors (Before)
variable {x y z : Surreal.{u}}

theorem candidate_translation (a : Before z x) (b : Before z y) (nx : x ≠ 0) :
    expRelated candidate x y ↔ expRelated candidate (x+z) (y+z) :=
  exp_translation native_data a b nx

theorem candidate_scale_pred {e : Scale.{u}} (h : expRelated candidate x e.val)
    (nx : x ≠ 0) : ∃ d : Scale.{u}, x = d.val := by
  rw [exp_eq native_data] at h
  obtain ⟨d,r,_⟩ := scale_pred h nx
  exact ⟨d,r⟩

theorem candidate_least :
    IsLeast {R | Closed candidate.{u} R} (nonzeroRel candidate) :=
  least_relation native_data

theorem candidate_convex (x : Surreal.{u}) :
    Set.OrdConnected {y | expRelated candidate x y} := by
  rw [exp_eq native_data]
  exact related_convex native_data x

theorem candidate_downward (h : expRelated candidate x y) (k : PurelyInfinite y) :
    PurelyInfinite x := by
  rw [exp_eq native_data] at h
  exact pure_related native_data h k

end Dissertation.Phase2.Truncations
