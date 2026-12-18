import SurrealAnalysis.Exponential.P2ExpFactors
import SurrealAnalysis.Exponential.P2ExpUniform

/-! Theorem 2, exponential clause, with the exact cut of Definition 72. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic

theorem solution : UniformCut candidate.{u} := uniform_candidate taylor_bounds

theorem exists_unique : ∃! E : Map.{u}, UniformCut E :=
  ⟨candidate,solution,fun _ h => unique (guarded_iff.mp h) (guarded_iff.mp solution)⟩

theorem exponential : (∀ x, 0 < candidate.{u} x) ∧ StrictMono candidate.{u} ∧
    Syntax.Generated (liftOne candidate.{u}) ∧
    liftOne candidate.{u} = Syntax.construct stock rule ∧
    Eval.Uniform (rule.eval stock (liftOne candidate.{u})) (liftOne candidate.{u}) :=
  entire solution

end Dissertation.Phase2.Compounds.Exponential
