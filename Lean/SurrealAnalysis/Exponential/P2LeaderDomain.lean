import SurrealAnalysis.ExponentTheory.GroundDiagram

/-! §6.3. The Archimedean characterization determines the leading
exponent exactly on nonzero inputs. This makes no genetic admission claim. -/
universe u
namespace Dissertation.Phase2.LeadingExponent
open Dissertation.LeaderGraph Dissertation.GroundDiagram

theorem domain_iff (x : Surreal.{u}) : (∃! y, Leader x y) ↔ x ≠ 0 := by
  constructor
  · rintro ⟨_,h,_⟩
    exact leader_ne h
  intro h
  obtain ⟨y,g⟩ := leader_exists h
  exact ⟨y,g,fun _ q => leader_unique q g⟩

theorem no_entire_graph : ¬ ∃ c : Surreal.{u} → Surreal.{u}, ∀ x, Leader x (c x) := by
  rintro ⟨_,h⟩
  exact leader_ne (h 0) rfl

end Dissertation.Phase2.LeadingExponent
