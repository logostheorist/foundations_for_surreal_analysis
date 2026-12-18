import SurrealAnalysis.Trees.P2SignSequence

/-! Canonical sign predecessors for the positivity remark, distinct from
forms with all dominated and reversible moves removed. -/

noncomputable section
namespace Dissertation.Phase2.Games
open Dissertation.SurdReview
universe u

theorem canonical_sign_test (x : Surreal.{u}) :
    (0 ∈ (canonical x).L ↔ 0 < x) ∧ (0 ∈ (canonical x).R ↔ x < 0) := by
  exact ⟨⟨fun h => h.2, fun h => ⟨⟨Signs.zero_prefix x,h.ne⟩,h⟩⟩,
    ⟨fun h => h.2, fun h => ⟨⟨Signs.zero_prefix x,h.ne'⟩,h⟩⟩⟩

end Dissertation.Phase2.Games
