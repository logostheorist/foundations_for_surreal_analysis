import SurrealAnalysis.Games.B004
import Mathlib.SetTheory.Surreal.Basic

/-!
# Up lies below every positive surreal

The comparison is the standard Conway game order, not the simplicity order.
`Numeric` requires a number representation, including numeric options at
every subposition. The result is then descended to the surreal quotient.
-/

namespace Dissertation.B004

open SetTheory
open scoped PGame

universe u

noncomputable section

namespace Positions

/-- Star is below every positive number form, including transfinite forms. -/
theorem star_lt_positive_numeric (x : PGame.{u}) :
    x.Numeric → (0 : PGame.{u}) < x → PGame.star < x := by
  induction x using PGame.moveRecOn with
  | _ x _ihL ihR =>
    intro hx hpos
    apply lt_iff_le_not_le.mpr
    constructor
    · apply PGame.le_of_forall_lf
      · intro _i
        exact PGame.lf_of_lt hpos
      · intro j
        exact PGame.lf_of_lt
          (ihR j (hx.moveRight j) (lt_trans hpos (hx.lt_moveRight j)))
    · apply PGame.not_le.mpr
      exact PGame.lf_of_moveRight_le (j := PUnit.unit) hpos.le

/-- Up is below every positive number form. -/
theorem up_lt_positive_numeric {x : PGame.{u}} (hx : x.Numeric)
    (hpos : (0 : PGame.{u}) < x) : up < x := by
  apply lt_iff_le_not_le.mpr
  constructor
  · apply PGame.le_of_forall_lf
    · intro _i
      exact PGame.lf_of_lt hpos
    · intro j
      exact PGame.lf_of_moveRight_le (j := PUnit.unit)
        (star_lt_positive_numeric _ (hx.moveRight j)
          (lt_trans hpos (hx.lt_moveRight j))).le
  · apply PGame.not_le.mpr
    exact PGame.lf_of_moveRight_le (j := PUnit.unit)
      (star_lt_positive_numeric x hx hpos).le

end Positions

/-- Up is strictly below every positive surreal, in the quotient game order. -/
theorem up_lt_positive_surreal (a : Surreal.{u}) (ha : 0 < a) :
    up < Surreal.toGame a := by
  induction a using Quotient.inductionOn with
  | h a =>
    exact Positions.up_lt_positive_numeric a.property ha

/-- The requested universal bound, together with positivity of up. -/
theorem up_infinitesimal :
    (0 : Game.{u}) < up ∧
      ∀ a : Surreal.{u}, 0 < a → up < Surreal.toGame a :=
  ⟨zero_lt_up, up_lt_positive_surreal⟩

/-- No surreal number has the same game value as up. -/
theorem up_ne_surreal (a : Surreal.{u}) : up ≠ Surreal.toGame a := by
  intro h
  have hgame : (0 : Game.{u}) < Surreal.toGame a := by
    rw [← h]
    exact zero_lt_up
  have ha : 0 < a := by
    induction a using Quotient.inductionOn with
    | h a => exact hgame
  exact (ne_of_lt (up_lt_positive_surreal a ha)) h

end

end Dissertation.B004
