import SurrealAnalysis.Trees.P2SignPairsSum
import SurrealAnalysis.Ordinals.OmegaExamples

/-! The displayed sign formula at label `signsequencetheorem`, read with
the literal index range i < φ(a). This tests that range at the empty word.
It does not assume a block rule at nonempty words. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 (phi phi_zero)
open Dissertation.SurdReview (omegaMap)
open Dissertation.CutReview (om_zero)
open Ordinal

def displayedOmega (x : Surreal.{u}) : Surreal.{u} :=
  joinPairs (fun i => omega0 ^ gamma x i)
    (fun i => omega0 ^ (gamma x i + 1) * beta x i) (phi x)

theorem empty_join (a b : Ordinal.{u} → Ordinal.{u}) : joinPairs a b 0 = 0 := by
  rw [← length_eq_zero_iff,length_joinPairs,sum_zero]

theorem displayed_zero : displayedOmega (0 : Surreal.{u}) = 0 := by
  rw [displayedOmega,phi_zero,empty_join]

theorem omega_zero_obstruction :
    omegaMap (0 : Surreal.{u}) = 1 ∧ displayedOmega (0 : Surreal.{u}) = 0 ∧
    omegaMap (0 : Surreal.{u}) ≠ displayedOmega (0 : Surreal.{u}) := by
  rw [om_zero,displayed_zero]
  exact ⟨rfl,rfl,one_ne_zero⟩

end Dissertation.Phase2.Signs
