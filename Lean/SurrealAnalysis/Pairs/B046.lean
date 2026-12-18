import SurrealAnalysis.Pairs.Sumset
import SurrealAnalysis.Pairs.CardinalBound
import SurrealAnalysis.Pairs.Counterexamples
import SurrealAnalysis.Pairs.B045

/-! Theorem 35. The third clause also gives the exact, untrimmed count. -/
noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Ordinal
open scoped NaturalOps Cardinal

theorem certified :
    (∀ x y : Surreal.{u}, phi x < omega0 → phi y < omega0 → phi (x*y) < omega0) ∧
    IsLUB {i : Ordinal.{u} | ∃ x y : Surreal.{u}, phi x = 1 ∧ phi y = 1 ∧
      phi (x*y) = i} omega0 ∧
    (∀ n : ℕ, 0 < n → ∃ x y : Surreal.{u}, phi x = omega0 ∧ phi y = 1 ∧
      phi (x*y) = omega0 * n ∧ infPart (phi (x*y)) = omega0 * n) ∧
    (∀ x y : Surreal.{u}, phi (x*y) <
      ((infPart (phi x) ♯ infPart (phi y)) + omega0) *
      ((infPart (phi x) + omega0) ⨳ (infPart (phi y) + omega0))) ∧
    (∀ (κ : Cardinal.{u}) (x y : Surreal.{u}), ℵ₀ ≤ κ → (phi x).card ≤ κ →
      (phi y).card ≤ κ → (phi (x*y)).card ≤ κ) :=
  ⟨fun _ _ => finiteClosure,sharp,transfinite,ordinal_bound,fun _ _ _ => cardinal_bound⟩

theorem published_failure :
    ∃ x y : Surreal.{u}, phi x = 1 ∧ phi y = 1 ∧ phi (x*y) = 4 := by
  obtain ⟨a,b,c⟩ := witnesses.{u} 3
  exact ⟨_,_,a,b,by simpa using c⟩

end Dissertation.B046
