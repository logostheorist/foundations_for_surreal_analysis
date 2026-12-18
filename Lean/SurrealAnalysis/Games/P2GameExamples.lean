import SurrealAnalysis.Games.P2GameOutcome
import SurrealAnalysis.Games.UpInfinitesimal

/-! The normal-play examples of §2.1 on the quotient by mutual weak comparison. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory B004
open scoped PGame
universe u

theorem four_examples :
    outcome (0 : Game.{u}) = P ∧ outcome (1 : Game.{u}) = L ∧
    outcome (-(1 : Game.{u})) = R ∧ outcome star.{u} = N := by
  have h : (0 : Game.{u}) < 1 := PGame.zero_lt_one
  exact ⟨outcome_P.mpr rfl, outcome_L.mpr h, outcome_R.mpr (neg_lt_zero.mpr h),
    outcome_N.mpr PGame.star_fuzzy_zero⟩

theorem star_order_two : star.{u} ≠ 0 ∧ star.{u} + star = 0 := by
  have hn : -star.{u} = star := congrArg (fun g : PGame.{u} => (⟦g⟧ : Game)) PGame.neg_star
  refine ⟨fun e => zero_star_incomparable.1 e.ge, ?_⟩
  exact (congrArg (star.{u} + ·) hn.symm).trans (add_neg_cancel _)

theorem star_pair_outcome : outcome (star.{u} + star) = P :=
  outcome_P.mpr star_order_two.2

theorem star_moves (p : Side) :
    Nonempty (Moves p PGame.star.{u}) ∧ ∀ i, play p PGame.star.{u} i = 0 := by
  cases p
  · exact ⟨⟨PUnit.unit⟩, fun _ => rfl⟩
  · exact ⟨⟨PUnit.unit⟩, fun _ => rfl⟩

theorem star_pair_moves (p : Side) (i : Moves p (PGame.star.{u} + PGame.star)) :
    (⟦play p (PGame.star + PGame.star) i⟧ : Game.{u}) = star := by
  cases p
  · change (⟦(PGame.star + PGame.star).moveLeft i⟧ : Game.{u}) = star
    apply PGame.leftMoves_add_cases (x := PGame.star) (y := PGame.star) i
    · intro j
      rw [PGame.add_moveLeft_inl,PGame.star_moveLeft]
      exact zero_add star
    · intro j
      rw [PGame.add_moveLeft_inr,PGame.star_moveLeft]
      exact add_zero star
  · change (⟦(PGame.star + PGame.star).moveRight i⟧ : Game.{u}) = star
    apply PGame.rightMoves_add_cases (x := PGame.star) (y := PGame.star) i
    · intro j
      rw [PGame.add_moveRight_inl,PGame.star_moveRight]
      exact zero_add star
    · intro j
      rw [PGame.add_moveRight_inr,PGame.star_moveRight]
      exact add_zero star

/-- Distinguish a game value from its options. The empty form and the sum
of two stars have the same value but different option sets. -/
theorem no_intrinsic_left :
    ¬ ∃ moves : Game.{u} → Set Game.{u}, ∀ (g : PGame.{u}) (v : Game.{u}),
      v ∈ moves ⟦g⟧ ↔ ∃ i, (⟦g.moveLeft i⟧ : Game) = v := by
  rintro ⟨moves,h⟩
  let i := PGame.toLeftMovesAdd (x := PGame.star.{u}) (y := PGame.star) (.inl default)
  have hm : star.{u} ∈ moves (star + star) :=
    (h (PGame.star + PGame.star) _).mpr
      ⟨i, star_pair_moves .left i⟩
  rw [star_order_two.2] at hm
  obtain ⟨i,_⟩ := (h 0 _).mp hm
  exact isEmptyElim i

theorem up_confused_star : Game.Fuzzy up.{u} star := by
  rw [confused_iff]
  rintro (h|h)
  · have e : PGame.star ≤ Positions.up.{u} := h
    exact PGame.lf_irrefl PGame.star (PGame.lf_moveRight_of_le e PUnit.unit)
  · have e : Positions.up.{u} ≤ PGame.star := h
    exact (PGame.lf_moveRight_of_le e PUnit.unit).not_ge Positions.zero_le_up

theorem up_pair_gt_star : star.{u} < up + up := by
  have hk : (0 : Game.{u}) < up + up := add_pos zero_lt_up zero_lt_up
  have h₁ : star.{u} < star + up := lt_add_of_pos_right _ zero_lt_up
  have h₂ : star.{u} < up + star := lt_add_of_pos_left _ zero_lt_up
  change PGame.star.{u} < Positions.up + Positions.up
  apply PGame.lt_of_le_of_lf
  · apply PGame.le_of_forall_lf
    · intro i
      rw [PGame.star_moveLeft]
      exact PGame.lf_of_lt hk
    · intro j
      apply PGame.rightMoves_add_cases j
      · intro i
        rw [PGame.add_moveRight_inl]
        exact PGame.lf_of_lt h₁
      · intro i
        rw [PGame.add_moveRight_inr]
        exact PGame.lf_of_lt h₂
  · exact PGame.lf_of_moveRight_le (j := PUnit.unit) hk.le

theorem up_down_chains (n : ℕ) :
    n • up.{u} < (n+1) • up ∧ (n+1) • down.{u} < n • down := by
  rw [succ_nsmul,succ_nsmul]
  exact ⟨lt_add_of_pos_right _ zero_lt_up,add_lt_of_neg_right _ down_lt_zero⟩

theorem down_ne_surreal (a : Surreal.{u}) : down ≠ Surreal.toGame a := by
  intro e
  have ne : -up.{u} = down := congrArg (fun g : PGame.{u} => (⟦g⟧ : Game)) Positions.neg_up
  have neg : Surreal.toGame (-a) = -Surreal.toGame a := by
    induction a using Quotient.inductionOn
    rfl
  apply up_ne_surreal (-a)
  rw [neg, ← e, ← ne, neg_neg]

theorem ordered_group : Nonempty (OrderedAddCommGroup Game.{u}) :=
  ⟨inferInstance⟩

theorem neg_options (g : PGame.{u}) :
    (∀ i, (-g).moveLeft (PGame.toLeftMovesNeg i) = -g.moveRight i) ∧
    (∀ j, (-g).moveRight (PGame.toRightMovesNeg j) = -g.moveLeft j) :=
  ⟨PGame.moveLeft_neg,PGame.moveRight_neg⟩

end Dissertation.Phase2.Games
