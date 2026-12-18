import SurrealAnalysis.Ancestors.P2CompoundClosure

/-! The function in the infinity-gap example of §2.4.3.
The diagonal repeats coordinate zero, as the grammar permits. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview

theorem generated_omega_square :
    Generated (fun x : Inputs.{u} 1 => omegaMap ((x 0)^2)) := by
  simp only [pow_two]
  exact generated_omega.compose ((Generated.coord 0).mul (.coord 0))

end Dissertation.Phase2.Compounds.Syntax
