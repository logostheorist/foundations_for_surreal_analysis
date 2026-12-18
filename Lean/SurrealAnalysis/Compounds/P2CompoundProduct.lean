import SurrealAnalysis.Compounds.P2CompoundSelective
import Mathlib.SetTheory.Surreal.Multiplication

/-! The equal-valued presentations of two in §3.1. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory
open scoped PGame
universe u

def A : PGame.{u} := .mk PUnit PEmpty (fun _ => 1) PEmpty.elim
def B : PGame.{u} := .mk (ULift Bool) PEmpty (fun b => if b.down then 1 else 0) PEmpty.elim

theorem A_two : A.{u} ≈ 1 + 1 := by
  apply covers_equiv
  · constructor
    · intro i
      apply PGame.leftMoves_add_cases i
      · intro j
        rw [PGame.add_moveLeft_inl,PGame.one_moveLeft]
        exact ⟨PUnit.unit,(PGame.zero_add_equiv 1).1⟩
      · intro j
        rw [PGame.add_moveLeft_inr,PGame.one_moveLeft]
        exact ⟨PUnit.unit,(PGame.add_zero_equiv 1).1⟩
    · intro j
      apply PGame.rightMoves_add_cases j <;> exact fun k => isEmptyElim k
  · constructor
    · intro i
      refine ⟨PGame.toLeftMovesAdd (.inl default), ?_⟩
      rw [PGame.add_moveLeft_inl,PGame.one_moveLeft]
      exact (PGame.zero_add_equiv 1).2
    · exact fun i => isEmptyElim (α := PEmpty) i

theorem B_A : B.{u} ≈ A := by
  apply covers_equiv
  · exact ⟨fun i => ⟨⟨true⟩,le_rfl⟩, fun j => isEmptyElim (α := PEmpty) j⟩
  · constructor
    · rintro ⟨_|_⟩
      · exact ⟨PUnit.unit,PGame.zero_lt_one.le⟩
      · exact ⟨PUnit.unit,le_rfl⟩
    · exact fun i => isEmptyElim (α := PEmpty) i

theorem star_left (x : PGame.{u}) (i : x.LeftMoves) :
    (⟦(x * PGame.star).moveLeft (PGame.toLeftMovesMul (.inl (i,PUnit.unit)))⟧ : Game) =
      ⟦x.moveLeft i * PGame.star⟧ := by
  rw [PGame.mul_moveLeft_inl,PGame.star_moveLeft]
  simp

theorem star_right (x : PGame.{u}) (i : x.LeftMoves) :
    (⟦(x * PGame.star).moveRight (PGame.toRightMovesMul (.inl (i,PUnit.unit)))⟧ : Game) =
      ⟦x.moveLeft i * PGame.star⟧ := by
  rw [PGame.mul_moveRight_inl,PGame.star_moveRight]
  simp

theorem A_star : A.{u} * PGame.star ≈ 0 := by
  have h : (⟦A.{u}.moveLeft PUnit.unit * PGame.star⟧ : Game) = ⟦PGame.star⟧ :=
    PGame.quot_one_mul _
  constructor
  · apply PGame.le_zero_lf.mpr
    intro k
    apply PGame.leftMoves_mul_cases k
    · rintro ⟨⟩ ⟨⟩
      apply PGame.lf_iff_game_lf.mpr
      rw [star_left,h]
      exact PGame.star_lf_zero
    · exact fun i => isEmptyElim (α := PEmpty) i
  · apply PGame.zero_le_lf.mpr
    intro k
    apply PGame.rightMoves_mul_cases k
    · rintro ⟨⟩ ⟨⟩
      apply PGame.lf_iff_game_lf.mpr
      rw [star_right,h]
      exact PGame.zero_lf_star
    · exact fun i => isEmptyElim (α := PEmpty) i

theorem B_star : B.{u} * PGame.star ‖ 0 := by
  have h : (⟦B.{u}.moveLeft ⟨false⟩ * PGame.star⟧ : Game) = 0 := PGame.quot_zero_mul _
  constructor
  · apply PGame.lf_of_moveRight_le (j := PGame.toRightMovesMul (x := B.{u}) (y := PGame.star) (.inl (⟨false⟩,PUnit.unit)))
    exact PGame.le_iff_game_le.mpr ((star_right B ⟨false⟩).trans h).le
  · apply PGame.lf_of_le_moveLeft (i := PGame.toLeftMovesMul (x := B.{u}) (y := PGame.star) (.inl (⟨false⟩,PUnit.unit)))
    exact PGame.le_iff_game_le.mpr ((star_left B ⟨false⟩).trans h).ge

theorem product_counterexample :
    A.{u} ≈ B ∧ ¬ A.{u} * PGame.star ≈ B * PGame.star := by
  refine ⟨PGame.Equiv.symm B_A, fun h => ?_⟩
  exact B_star.1.not_ge (A_star.2.trans h.1)

theorem number_product {x x' y y' : PGame.{u}} (hx : x.Numeric) (hx' : x'.Numeric)
    (hy : y.Numeric) (hy' : y'.Numeric) (a : x ≈ x') (b : y ≈ y') :
    (x * y).Numeric ∧ (x * y ≈ x' * y') :=
  ⟨hx.mul hy, PGame.Equiv.mul_congr hx hx' hy hy' a b⟩

theorem difference_product {a b c d : Surreal.{u}} (hab : b < a) (hcd : d < c) :
    a*d-b*d < a*c-b*c := by
  rw [← sub_mul, ← sub_mul]
  exact mul_lt_mul_of_pos_left hcd (sub_pos.mpr hab)

end Dissertation.Phase2.Compounds
