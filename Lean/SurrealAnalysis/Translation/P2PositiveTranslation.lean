import SurrealAnalysis.Passing.Passing

/-! B189 and B190. Positive translation with nonpositive upper exponent. -/
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
local notation "ι" => Ordinal.toSurreal

/-- The interval crossing zero includes both boundary cases. -/
theorem positive_translation {a b c : Surreal.{u}} (ba : b < a) (_ha : a ≤ 0) (hc : 0 < c) :
    Passing.Red (b+c) (a+c) ↔
      (0 < c ∧ c < -a) ∨ (-b < c ∧ a+c < ι (alpha (b+c))) := by
  have lt := add_lt_add_right ba c
  rcases lt_or_ge c (-a) with low | left
  · have neg : a+c < 0 := by linarith
    exact iff_of_true (Passing.cell_test.mpr ⟨lt,neg.trans_le (nonneg _)⟩)
      (Or.inl ⟨hc,low⟩)
  rcases le_or_gt c (-b) with right | high
  · have loss : ¬ Passing.Red (b+c) (a+c) := by
      intro red
      apply (shared_cell lt).mp red.2
      refine ⟨0,?_,?_⟩ <;> rw [emb_zero] <;> linarith
    exact iff_of_false loss (fun h => h.elim (fun p => (not_lt_of_ge left) p.2)
      (fun p => (not_lt_of_ge right) p.1))
  · have noLow : ¬ (0 < c ∧ c < -a) := fun p => (not_lt_of_ge left) p.2
    rw [Passing.cell_test, and_iff_right lt, or_iff_right noLow, and_iff_right high]

/-- At upper exponent zero the first branch of positive_translation is empty. -/
theorem zero_case {b c : Surreal.{u}} (hb : b < 0) (hc : 0 < c) :
    ¬ Passing.Red (b+c) c ↔ (0 < c ∧ c ≤ -b) ∨ (-b < c ∧ ι (alpha (b+c)) ≤ c) := by
  have h := positive_translation hb le_rfl hc
  simp only [zero_add, neg_zero, and_iff_right hc, not_lt.mpr hc.le, false_or] at h
  rw [h, and_iff_right hc]
  rcases le_or_gt c (-b) with l|l
  · simp [l,not_lt.mpr l]
  · simp [l,not_le.mpr l]

end Dissertation.Phase2.Reduction
