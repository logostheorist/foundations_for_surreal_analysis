import SurrealAnalysis.Compounds.P2CompoundProduct
import Mathlib.SetTheory.Surreal.Dyadic

/-! Finite presentation tests for the binary compounds. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory
open scoped PGame Classical
universe u

def Z : PGame.{u} := .mk PUnit PUnit (fun _ => -1) (fun _ => 1)
def K : PGame.{u} := .mk PUnit PEmpty (fun _ => Z) PEmpty.elim
def source : PGame.{u} := .mk PUnit PUnit (fun _ => 0) (fun _ => K)
def three : PGame.{u} := .mk PUnit PEmpty (fun _ => A) PEmpty.elim

theorem Z_zero : Z.{u} ≈ 0 :=
  ⟨PGame.le_zero_lf.mpr fun _ => PGame.lf_of_lt (PGame.neg_lt_zero_iff.mpr PGame.zero_lt_one),
    PGame.zero_le_lf.mpr fun _ => PGame.zero_lf_one⟩

theorem numeric_Z : Z.{u}.Numeric :=
  .mk (fun _ _ => (PGame.neg_lt_zero_iff.mpr PGame.zero_lt_one).trans PGame.zero_lt_one)
    (fun _ => PGame.numeric_one.neg) (fun _ => PGame.numeric_one)

theorem K_one : K.{u} ≈ 1 := by
  exact covers_equiv ⟨fun _ => ⟨PUnit.unit,Z_zero.2⟩,fun i => isEmptyElim i⟩
    ⟨fun _ => ⟨default,Z_zero.1⟩,fun i => isEmptyElim (α := PEmpty) i⟩

theorem numeric_source : source.{u}.Numeric :=
  .mk (fun _ _ => PGame.lt_of_lt_of_equiv PGame.zero_lt_one (PGame.Equiv.symm K_one))
    (fun _ => PGame.numeric_zero)
    (fun _ => PGame.Numeric.mk (x := K) (fun _ j => isEmptyElim (α := PEmpty) j)
      (fun _ => numeric_Z) (fun j => isEmptyElim (α := PEmpty) j))

theorem terminal_zero : Terminal (0 : PGame.{u}) := ⟨inferInstance,inferInstance⟩
theorem active_one : ¬ Terminal (1 : PGame.{u}) := fun h => h.1.false default
theorem active_neg : ¬ Terminal (-(1 : PGame.{u})) := fun h => h.2.false PUnit.unit
theorem active_Z : ¬ Terminal Z.{u} := fun h => h.1.false PUnit.unit
theorem active_K : ¬ Terminal K.{u} := fun h => h.1.false PUnit.unit
theorem active_source : ¬ Terminal source.{u} := fun h => h.1.false PUnit.unit

theorem ordinal_eq (x y : PGame.{u}) : compound .ordinal x y =
    .mk _ _ (Sum.elim x.moveLeft (fun i => compound .ordinal x (y.moveLeft i)))
      (Sum.elim x.moveRight (fun j => compound .ordinal x (y.moveRight j))) := by
  cases x
  cases y
  rfl

theorem ordinal_zero (x : PGame.{u}) : compound .ordinal x 0 ≈ x := by
  rw [ordinal_eq]
  apply covers_equiv
  · exact ⟨fun i => ⟨.inl i,le_rfl⟩, fun j => ⟨.inl j,le_rfl⟩⟩
  · constructor
    · rintro (i|i)
      · exact ⟨i,le_rfl⟩
      · exact isEmptyElim i
    · rintro (j|j)
      · exact ⟨j,le_rfl⟩
      · exact isEmptyElim j

theorem ordinal_O_one : compound .ordinal (0 : PGame.{u}) 1 ≈ 1 := by
  rw [ordinal_eq]
  apply covers_equiv
  · exact ⟨fun i => ⟨.inr i,(ordinal_zero 0).2⟩,fun j => isEmptyElim j⟩
  · constructor
    · rintro (i|i)
      · exact isEmptyElim i
      · exact ⟨i,(ordinal_zero 0).1⟩
    · rintro (j|j) <;> exact isEmptyElim j

theorem ordinal_Z_one : compound .ordinal Z.{u} 1 ≈ PGame.powHalf 1 := by
  have v := PGame.Equiv.trans (ordinal_zero Z.{u}) Z_zero
  rw [ordinal_eq]
  apply covers_equiv
  · exact ⟨fun _ => ⟨.inr default,v.2⟩,fun _ => ⟨.inl PUnit.unit,le_rfl⟩⟩
  · constructor
    · rintro (i|i)
      · exact ⟨default,(PGame.neg_lt_zero_iff.mpr PGame.zero_lt_one).le⟩
      · exact ⟨default,v.1⟩
    · rintro (j|j)
      · exact ⟨default,le_rfl⟩
      · exact isEmptyElim j

abbrev seq := compound.{u} .sequential

theorem seq_eq (x y : PGame.{u}) : seq x y = if Terminal x then y else
    .mk x.LeftMoves x.RightMoves (fun i => seq (x.moveLeft i) y)
      (fun j => seq (x.moveRight j) y) := by
  cases x
  cases y
  rfl

theorem seq_zero (y : PGame.{u}) : seq 0 y = y := by rw [seq_eq,if_pos terminal_zero]

theorem numeric_A : A.{u}.Numeric :=
  .mk (fun _ j => isEmptyElim (α := PEmpty) j) (fun _ => PGame.numeric_one)
    (fun j => isEmptyElim (α := PEmpty) j)

theorem A_gt_one : (1 : PGame.{u}) < A := numeric_A.moveLeft_lt PUnit.unit

theorem A_pos : (0 : PGame.{u}) < A :=
  PGame.zero_lt_one.trans A_gt_one

theorem seq_neg : seq (-1) A.{u} ≈ 0 := by
  rw [seq_eq,if_neg active_neg]
  constructor
  · exact PGame.le_zero_lf.mpr fun i => isEmptyElim (α := PEmpty) i
  · apply PGame.zero_le_lf.mpr
    intro j
    change 0 ⧏ seq (PGame.moveRight (-1) j) A
    rw [PGame.moveRight_neg',PGame.one_moveLeft,neg_zero,seq_zero]
    exact PGame.lf_of_lt A_pos

theorem seq_one : seq 1 A.{u} ≈ three := by
  rw [seq_eq,if_neg active_one]
  apply covers_equiv
  · exact ⟨fun _ => ⟨PUnit.unit,(seq_zero A).ge⟩,fun j => isEmptyElim (α := PEmpty) j⟩
  · exact ⟨fun _ => ⟨PUnit.unit,(seq_zero A).le⟩,fun j => isEmptyElim (α := PEmpty) j⟩

theorem seq_Z : seq Z A.{u} ≈ 1 := by
  rw [seq_eq,if_neg active_Z]
  constructor <;> rw [PGame.le_def]
  · exact ⟨fun _ => .inl ⟨default,seq_neg.1⟩,fun j => isEmptyElim j⟩
  · refine ⟨fun _ => .inl ⟨PUnit.unit,seq_neg.2⟩,fun _ => .inl ?_⟩
    change ∃ i, (1 : PGame.{u}) ≤ (seq 1 A).moveLeft i
    rw [seq_eq,if_neg active_one]
    refine ⟨PUnit.unit, ?_⟩
    change (1 : PGame.{u}) ≤ seq 0 A
    rw [seq_zero]
    exact A_gt_one.le

theorem seq_K : seq K A.{u} ≈ A := by
  rw [seq_eq,if_neg active_K]
  apply covers_equiv
  · exact ⟨fun _ => ⟨PUnit.unit,seq_Z.2⟩,fun j => isEmptyElim (α := PEmpty) j⟩
  · exact ⟨fun _ => ⟨PUnit.unit,seq_Z.1⟩,fun j => isEmptyElim (α := PEmpty) j⟩

theorem sequential_not_numeric : ¬ (seq source A.{u}).Numeric := by
  rw [seq_eq,if_neg active_source]
  intro h
  have bad : seq 0 A.{u} < seq K A := h.left_lt_right PUnit.unit PUnit.unit
  rw [seq_zero] at bad
  exact not_le_of_gt bad seq_K.1

end Dissertation.Phase2.Compounds
