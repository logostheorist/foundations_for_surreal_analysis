import SurrealAnalysis.Passing.Passing

/-! Correction 155. The second rule on the original coefficients is
unnecessary for deciding loss of the first rule on the translates. -/
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address

theorem negative_translation {a b c : Surreal.{u}} (ba : b < a) (hc : c < 0) :
    ¬ Passing.Red (b+c) (a+c) ↔
      (-a ≤ c ∧ c ≤ -b) ∨ (-b < c ∧ c < 0 ∧ toSurreal (alpha (b+c)) ≤ a+c) := by
  have lt := add_lt_add_right ba c
  rw [Passing.cell_test,and_iff_right lt,not_lt]
  rcases lt_or_ge c (-a) with low | left
  · have neg : a+c < 0 := by linarith
    exact iff_of_false (neg.trans_le (nonneg _)).not_le
      (fun p => p.elim (fun h => low.not_le h.1) (fun h => by linarith [h.1]))
  rcases le_or_gt c (-b) with right | high
  · have e := (alpha_zero_iff (b+c)).mpr (by linarith)
    exact iff_of_true (by rw [e,emb_zero]; linarith) (.inl ⟨left,right⟩)
  simp [high,not_le.mpr high,hc]

end Dissertation.Phase2.Reduction
