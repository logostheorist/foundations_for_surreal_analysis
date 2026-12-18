import SurrealAnalysis.Compounds.P2CompoundExamples

/-! Comparisons on the same input pair under distinct rules. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory
open scoped PGame Classical
universe u

theorem joint_eq (x y : PGame.{u}) :
    compound .conjunctive x y =
      .mk (x.LeftMoves × y.LeftMoves) (x.RightMoves × y.RightMoves)
        (fun i => compound .conjunctive (x.moveLeft i.1) (y.moveLeft i.2))
        (fun j => compound .conjunctive (x.moveRight j.1) (y.moveRight j.2)) := by
  cases x
  cases y
  rfl

theorem continued_eq (x y : PGame.{u}) :
    compound .continued x y = if Terminal x ∨ Terminal y then x+y else
      .mk (x.LeftMoves × y.LeftMoves) (x.RightMoves × y.RightMoves)
        (fun i => compound .continued (x.moveLeft i.1) (y.moveLeft i.2))
        (fun j => compound .continued (x.moveRight j.1) (y.moveRight j.2)) := by
  cases x
  cases y
  rfl

theorem diminished_eq (x y : PGame.{u}) :
    compound .diminished x y = if Terminal x ∨ Terminal y then 0 else
      .mk _ _ (Sum.elim (fun i => compound .diminished (x.moveLeft i) y)
        (fun j => compound .diminished x (y.moveLeft j)))
        (Sum.elim (fun i => compound .diminished (x.moveRight i) y)
        (fun j => compound .diminished x (y.moveRight j))) := by
  cases x
  cases y
  rfl

theorem shortened_eq (x y : PGame.{u}) :
    compound .shortened x y = if Terminal x ∨ Terminal y then 0 else
    .mk _ _
      (alternatives (fun i => compound .shortened (x.moveLeft i) y)
        (fun j => compound .shortened x (y.moveLeft j))
        (fun i j => compound .shortened (x.moveLeft i) (y.moveLeft j)))
      (alternatives (fun i => compound .shortened (x.moveRight i) y)
        (fun j => compound .shortened x (y.moveRight j))
        (fun i j => compound .shortened (x.moveRight i) (y.moveRight j))) := by
  cases x
  cases y
  rfl

theorem side_eq (x y : PGame.{u}) :
    compound .side x y = .mk _ _
      (Sum.elim (fun i => compound .side (x.moveLeft i) y) y.moveLeft)
      (Sum.elim x.moveRight (fun j => compound .side x (y.moveRight j))) := by
  cases x
  cases y
  rfl

theorem joint_O : compound .conjunctive (0 : PGame.{u}) 1 ≈ 0 := by
  rw [joint_eq]
  exact ⟨PGame.le_zero_lf.mpr fun i => isEmptyElim i.1,
    PGame.zero_le_lf.mpr fun j => isEmptyElim j.1⟩

theorem joint_Z : compound .conjunctive Z.{u} 1 ≈ 1 := by
  have h : compound .conjunctive (-(1 : PGame.{u})) 0 ≈ 0 := by
    rw [joint_eq]
    exact ⟨PGame.le_zero_lf.mpr fun i => isEmptyElim i.2,
      PGame.zero_le_lf.mpr fun j => isEmptyElim j.2⟩
  rw [joint_eq]
  apply covers_equiv
  · exact ⟨fun _ => ⟨(PUnit.unit,PUnit.unit),h.2⟩,fun j => isEmptyElim j⟩
  · exact ⟨fun _ => ⟨default,h.1⟩,fun j => isEmptyElim j.2⟩

theorem continued_O : compound .continued (0 : PGame.{u}) 1 ≈ 1 := by
  rw [continued_eq,if_pos (.inl terminal_zero)]
  exact PGame.zero_add_equiv 1

theorem continued_Z : compound .continued Z.{u} 1 ≈ 0 := by
  rw [continued_eq,if_neg (not_or.mpr ⟨active_Z,active_one⟩)]
  constructor
  · apply PGame.le_zero_lf.mpr
    intro _
    change compound .continued (-1) (0 : PGame.{u}) ⧏ 0
    rw [continued_eq,if_pos (.inr terminal_zero)]
    exact PGame.lf_of_le_of_lf (PGame.add_zero_equiv _).1
      (PGame.lf_of_lt (PGame.neg_lt_zero_iff.mpr PGame.zero_lt_one))
  · exact PGame.zero_le_lf.mpr fun j => isEmptyElim j.2

private theorem as_star (x : PGame.{u}) (l : x.LeftMoves) (r : x.RightMoves)
    (hl : ∀ i, x.moveLeft i = 0) (hr : ∀ i, x.moveRight i = 0) : x ≈ PGame.star := by
  exact covers_equiv ⟨fun _ => ⟨l,(hl l).ge⟩, fun _ => ⟨r,(hr r).le⟩⟩
    ⟨fun i => ⟨default,(hl i).le⟩, fun j => ⟨default,(hr j).ge⟩⟩

theorem diminished_star : compound .diminished (1 : PGame.{u}) (-1) ≈ PGame.star := by
  rw [diminished_eq,if_neg (not_or.mpr ⟨active_one,active_neg⟩)]
  refine as_star _ (.inl PUnit.unit) (.inr PUnit.unit) ?_ ?_
  · rintro (_|i)
    · change compound .diminished 0 (-1 : PGame.{u}) = 0
      rw [diminished_eq,if_pos (.inl terminal_zero)]
    · exact isEmptyElim (α := PEmpty) i
  · rintro (i|i)
    · exact isEmptyElim i
    · change compound .diminished 1 ((-1 : PGame.{u}).moveRight i) = 0
      rw [PGame.moveRight_neg',PGame.one_moveLeft,neg_zero,diminished_eq,if_pos (.inr terminal_zero)]

theorem shortened_star : compound .shortened (1 : PGame.{u}) (-1) ≈ PGame.star := by
  rw [shortened_eq,if_neg (not_or.mpr ⟨active_one,active_neg⟩)]
  refine as_star _ (.inl PUnit.unit) (.inr (.inl PUnit.unit)) ?_ ?_
  · rintro (_|i|⟨_,i⟩)
    · change compound .shortened 0 (-1 : PGame.{u}) = 0
      rw [shortened_eq,if_pos (.inl terminal_zero)]
    · exact isEmptyElim (α := PEmpty) i
    · exact isEmptyElim (α := PEmpty) i
  · rintro (i|i|⟨i,_⟩)
    · exact isEmptyElim i
    · change compound .shortened 1 ((-1 : PGame.{u}).moveRight i) = 0
      rw [PGame.moveRight_neg',PGame.one_moveLeft,neg_zero,shortened_eq,if_pos (.inr terminal_zero)]
    · exact isEmptyElim i

theorem side_star : compound .side (-1 : PGame.{u}) 1 ≈ PGame.star := by
  rw [side_eq]
  refine as_star _ (.inr PUnit.unit) (.inl PUnit.unit) ?_ ?_
  · rintro (i|i)
    · exact isEmptyElim (α := PEmpty) i
    · rfl
  · rintro (i|i)
    · change (-1 : PGame.{u}).moveRight i = 0
      rw [PGame.moveRight_neg',PGame.one_moveLeft,neg_zero]
    · exact isEmptyElim i

theorem gamecompounds :
    sel (1 : PGame.{u}) (-1) ≈ 0 ∧
    ¬ sel (1 : PGame.{u}) (-1) ≈ compound .shortened 1 (-1) := by
  have h : sel (1 : PGame.{u}) (-1) ≈ 0 :=
    PGame.Equiv.trans (selective_sum _ _ PGame.numeric_one PGame.numeric_one.neg).2
      (PGame.add_neg_cancel_equiv 1)
  exact ⟨h,fun e => PGame.star_lf_zero.not_ge ((h.2.trans e.1).trans shortened_star.1)⟩

end Dissertation.Phase2.Compounds
