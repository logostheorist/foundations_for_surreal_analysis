import SurrealAnalysis.NestedRank.P2GeneralLevel
import SurrealAnalysis.Compounds.P2CompoundExactGrid

/-! The two obstructions in the current individual adjunction grammar. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations.General
open Dissertation.GeneralRank Dissertation.SurdReview Compounds.Syntax

theorem generated_cycle : Generated (fun x : Inputs.{u} 1 => twoValues (x 0)) :=
  (Generated.literal 1).add generated_step

theorem generated_gate : Generated (fun x : Inputs.{u} 1 => GeneralRank.gate (x 0)) :=
  (Generated.literal 1).add (((Generated.coord 0).sub (.literal 1)).mul
    ((generated_step.compose ((Generated.coord 0).sub generated_omega)).mul
      (generated_step.compose (generated_omega.sub (.coord 0)))))

end Dissertation.Phase2.Truncations.General
