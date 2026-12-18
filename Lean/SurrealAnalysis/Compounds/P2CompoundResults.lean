import SurrealAnalysis.Compounds.P2CompoundTests
import SurrealAnalysis.Games.P2GameOutcome

/-! §3.1 product outcomes and the numerical value of the sequential form. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds
open SetTheory Dissertation.Phase2.Games
open scoped PGame

theorem star_outcomes :
    (Wins .left false (A.{u} * PGame.star) ∧ Wins .right false (A.{u} * PGame.star)) ∧
    (Wins .left true (B.{u} * PGame.star) ∧ Wins .right true (B.{u} * PGame.star)) :=
  ⟨(fundamental _).1.mp (Quotient.sound A_star), (fundamental _).2.2.2.mp B_star⟩

theorem three_value : three.{u} ≈ 1+1+1 := by
  have h : three.{u} ≈ A + 1 := by
    apply covers_equiv
    · constructor
      · intro i
        apply PGame.leftMoves_add_cases i
        · intro j
          rw [PGame.add_moveLeft_inl]
          exact ⟨PUnit.unit,A_two.2⟩
        · intro j
          rw [PGame.add_moveLeft_inr,PGame.one_moveLeft]
          exact ⟨PUnit.unit,(PGame.add_zero_equiv A).1⟩
      · intro j
        apply PGame.rightMoves_add_cases j
        · exact fun k => isEmptyElim (α := PEmpty) k
        · exact fun k => isEmptyElim k
    · constructor
      · intro i
        refine ⟨PGame.toLeftMovesAdd (.inr default),?_⟩
        rw [PGame.add_moveLeft_inr,PGame.one_moveLeft]
        exact (PGame.add_zero_equiv A).2
      · exact fun j => isEmptyElim (α := PEmpty) j
  exact PGame.Equiv.trans h (PGame.add_congr_left A_two)

theorem sequential_three : seq 1 A.{u} ≈ 1+1+1 := PGame.Equiv.trans seq_one three_value

end Dissertation.Phase2.Compounds
