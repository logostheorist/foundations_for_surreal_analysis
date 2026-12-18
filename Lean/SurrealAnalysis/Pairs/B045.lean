import SurrealAnalysis.Pairs.Long

/-! The five conclusions for sign-pair complexity on Mathlib's Surreal.
There is no presentation, expansion, arithmetic, or witness hypothesis. -/
noncomputable section
universe u
namespace Dissertation.B045
open Ordinal
open scoped NaturalOps

theorem certified :
    (∀ x y, infPart (phi.{u} (x+y)) ≤ infPart (phi.{u} x) ♯ infPart (phi.{u} y)) ∧
    (∀ x y, phi.{u} (x+y) < (phi.{u} x ♯ phi.{u} y) + omega0) ∧
    IsLeast {xi | Uniform phi.{u} xi} omega0 ∧
    (∀ xi, ∃ x y, phi.{u} y < phi.{u} x ∧ crosses (phi.{u} x) (phi.{u} y) ∧
      phi.{u} x + phi.{u} y + xi < phi.{u} (x+y)) ∧
    (∀ x y, separated (phi.{u} x) (phi.{u} y) → phi.{u} (x+y) < phi.{u} x + phi.{u} y + omega0) :=
  ⟨Scale.infinite, Scale.strict_bound, Scale.least, Scale.unbounded, Scale.separated_bound⟩

end Dissertation.B045
