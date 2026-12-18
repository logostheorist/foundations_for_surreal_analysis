import Mathlib.SetTheory.Game.Basic

/-!
# B007: independent option quantifiers in the Conway game order

Both corrected formulations use Mathlib's existing order. The published
formula is represented separately solely to exhibit its counterexample.
All statements are polymorphic in the common universe of the game forms.
-/

namespace Dissertation.B007

open SetTheory

universe u

noncomputable section

/-- The two option families are quantified independently, including empty ones. -/
theorem ge_iff_forall_not_le (G H : PGame.{u}) :
    H ≤ G ↔
      (∀ r : G.RightMoves, ¬G.moveRight r ≤ H) ∧
      (∀ l : H.LeftMoves, ¬G ≤ H.moveLeft l) := by
  constructor
  · intro h
    obtain ⟨hL, hR⟩ := PGame.le_iff_forall_lf.mp h
    exact ⟨hR, hL⟩
  · rintro ⟨hR, hL⟩
    exact PGame.le_iff_forall_lf.mpr ⟨hL, hR⟩

/-- Equivalent formulation by independently negated existential quantifiers. -/
theorem ge_iff_no_options (G H : PGame.{u}) :
    H ≤ G ↔
      (¬∃ r : G.RightMoves, G.moveRight r ≤ H) ∧
      (¬∃ l : H.LeftMoves, G ≤ H.moveLeft l) := by
  rw [ge_iff_forall_not_le G H]
  simp only [not_exists]

/-- The criterion also computes the order on quotient game values. -/
theorem game_ge_iff_no_options (G H : PGame.{u}) :
    (⟦H⟧ : Game.{u}) ≤ ⟦G⟧ ↔
      (¬∃ r : G.RightMoves, G.moveRight r ≤ H) ∧
      (¬∃ l : H.LeftMoves, G ≤ H.moveLeft l) := by
  change H ≤ G ↔ _
  exact ge_iff_no_options G H

/-- The published joint existential, retained here only for the counterexample. -/
def PublishedComparison (G H : PGame.{u}) : Prop :=
  ¬∃ (r : G.RightMoves) (l : H.LeftMoves),
    G.moveRight r ≤ H ∨ G ≤ H.moveLeft l

/-- The published test holds vacuously because zero has no Right move. -/
theorem published_zero_one : PublishedComparison (0 : PGame.{u}) 1 := by
  rintro ⟨r, _l, _h⟩
  exact isEmptyElim r

/-- Mathlib's actual game order excludes zero being at least one. -/
theorem zero_not_ge_one : ¬(1 : PGame.{u}) ≤ 0 :=
  PGame.not_le.mpr PGame.zero_lf_one

/-- Both sides of the counterexample, using the standard quotient game order. -/
theorem published_counterexample :
    PublishedComparison (0 : PGame.{u}) 1 ∧ ¬(1 : Game.{u}) ≤ 0 :=
  ⟨published_zero_one, zero_not_ge_one⟩

end

end Dissertation.B007
