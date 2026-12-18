import Mathlib.SetTheory.Game.Basic

/-!
# B004: zero, star, up, and down

We use Mathlib's recursively defined Conway comparison, first on `PGame`
(game forms), then on `Game` (values modulo mutual weak comparison).
In particular, `<` is the strict game order, not the birthday/simplicity
relation, and `Fuzzy` means that neither weak comparison holds.

The concrete forms are `star = {0 | 0}`, `up = {0 | star}`, and
`down = {star | 0}`. The proof uses option comparisons and order reversal
under negation; it does not compute a disjunctive sum.
-/

namespace Dissertation.B004

open SetTheory
open scoped PGame

universe u

noncomputable section

namespace Positions

/-- The game form `{0 | star}`. -/
def up : PGame.{u} :=
  PGame.mk PUnit PUnit (fun _ => 0) (fun _ => PGame.star)

/-- The game form `{star | 0}`. -/
def down : PGame.{u} :=
  PGame.mk PUnit PUnit (fun _ => PGame.star) (fun _ => 0)

/-- Each direction fails because star has an option equal to zero. -/
theorem zero_fuzzy_star : (0 : PGame.{u}) ‖ PGame.star := by
  constructor
  · exact PGame.lf_of_le_moveLeft (i := PUnit.unit) (le_refl 0)
  · exact PGame.lf_of_moveRight_le (j := PUnit.unit) (le_refl 0)

theorem zero_not_le_star : ¬ (0 : PGame.{u}) ≤ PGame.star :=
  PGame.not_le.mpr zero_fuzzy_star.2

theorem star_not_le_zero : ¬ PGame.star ≤ (0 : PGame.{u}) :=
  PGame.not_le.mpr zero_fuzzy_star.1

/-- No Left option of zero, and star is not at most zero. -/
theorem zero_le_up : (0 : PGame.{u}) ≤ up := by
  apply PGame.le_of_forall_lf
  · intro i
    exact isEmptyElim i
  · intro _j
    exact zero_fuzzy_star.1

/-- Up's Left option is zero, which is at least zero. -/
theorem up_not_le_zero : ¬ up ≤ (0 : PGame.{u}) := by
  intro h
  have h' := PGame.moveLeft_lf_of_le h PUnit.unit
  exact PGame.lf_irrefl 0 h'

theorem zero_lt_up : (0 : PGame.{u}) < up :=
  lt_iff_le_not_le.mpr ⟨zero_le_up, up_not_le_zero⟩

/-- Star's Left option is below one; one has no Right option. -/
theorem star_le_one : PGame.star ≤ (1 : PGame.{u}) := by
  apply PGame.le_of_forall_lf
  · intro _i
    exact PGame.zero_lf_one
  · intro j
    exact isEmptyElim j

/-- Up's Left option is below one; one has no Right option. -/
theorem up_le_one : up ≤ (1 : PGame.{u}) := by
  apply PGame.le_of_forall_lf
  · intro _i
    exact PGame.zero_lf_one
  · intro j
    exact isEmptyElim j

/-- Up's Right option star is at most one, obstructing `1 ≤ up`. -/
theorem one_not_le_up : ¬ (1 : PGame.{u}) ≤ up := by
  apply PGame.not_le.mpr
  exact PGame.lf_of_moveRight_le (j := PUnit.unit) star_le_one

theorem up_lt_one : up < (1 : PGame.{u}) :=
  lt_iff_le_not_le.mpr ⟨up_le_one, one_not_le_up⟩

/-- Negation swaps the options; negating star leaves star. -/
theorem neg_up : -up.{u} = down := by
  simp [up, down]

theorem neg_one_lt_down : -(1 : PGame.{u}) < down := by
  rw [← neg_up]
  exact PGame.neg_lt_neg_iff.mpr up_lt_one

theorem down_lt_zero : down < (0 : PGame.{u}) := by
  rw [← neg_up]
  exact PGame.neg_lt_zero_iff.mpr zero_lt_up

end Positions

/-- The game value of `{0 | 0}`. -/
def star : Game.{u} := ⟦PGame.star⟧

/-- The game value of `{0 | star}`. -/
def up : Game.{u} := ⟦Positions.up⟧

/-- The game value of `{star | 0}`. -/
def down : Game.{u} := ⟦Positions.down⟧

theorem zero_fuzzy_star : Game.Fuzzy (0 : Game.{u}) star :=
  Positions.zero_fuzzy_star

/-- Fuzziness explicitly means the failure of both weak inequalities. -/
theorem zero_star_incomparable : ¬ (0 : Game.{u}) ≤ star ∧ ¬ star.{u} ≤ 0 :=
  ⟨Positions.zero_not_le_star, Positions.star_not_le_zero⟩

theorem zero_lt_up : (0 : Game.{u}) < up :=
  Positions.zero_lt_up

theorem up_lt_one : up < (1 : Game.{u}) :=
  Positions.up_lt_one

theorem neg_one_lt_down : -(1 : Game.{u}) < down :=
  Positions.neg_one_lt_down

theorem down_lt_zero : down < (0 : Game.{u}) :=
  Positions.down_lt_zero

/-- The requested comparisons, on game values in the standard partial order. -/
theorem requested_comparisons :
    Game.Fuzzy (0 : Game.{u}) star ∧
      ((0 : Game.{u}) < up ∧ up.{u} < 1) ∧
      (-(1 : Game.{u}) < down ∧ down.{u} < 0) :=
  ⟨zero_fuzzy_star, ⟨zero_lt_up, up_lt_one⟩,
    ⟨neg_one_lt_down, down_lt_zero⟩⟩

end

end Dissertation.B004
