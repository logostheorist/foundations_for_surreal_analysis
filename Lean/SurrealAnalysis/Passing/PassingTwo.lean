import SurrealAnalysis.Passing.Examples

/-! Passing Theorem 2, Correction 137. Work with the actual surreal
quotient and the shared-minus relation from TranslationCells.
The upper input's trivial ordinal head suffices for the sign test. -/
noncomputable section
universe u
namespace Dissertation.Passing
open Ordinal Dissertation.B049 Dissertation.SurdReview
local notation "ι" => Ordinal.toSurreal

variable {a b e : Surreal.{u}}

/-- Only the trivial upper head is needed for the equivalence.
The manuscript retains the additional hypotheses of Theorem 66. -/
theorem passing_two (ha : Dissertation.B049.head a = 0) :
    Red b a ↔ b < a ∧ (a < 0 ∨ (0 < b ∧ alpha a = alpha b)) := by
  rw [cell_test]
  constructor
  · rintro ⟨ba,h⟩
    refine ⟨ba,?_⟩
    rcases le_or_gt b 0 with hb | hb
    · rw [(alpha_zero_iff b).mpr hb,emb_zero] at h
      exact Or.inl h
    · exact Or.inr ⟨hb,le_antisymm (least h.le) (Dissertation.B049.mono ba.le)⟩
  · rintro ⟨ba,h | ⟨pb,eq⟩⟩
    · exact ⟨ba,h.trans_le (nonneg _)⟩
    · refine ⟨ba,?_⟩
      rw [← eq]
      refine (major a).lt_of_ne ?_
      intro h
      rw [h,head_ord] at ha
      rw [ha,emb_zero] at h
      exact (pb.trans ba).ne' h

/-- Theorem 43's nonordinal-exponent branch via Archimedean comparison.
Strict inequality with the least ordinal majorant expresses nonordinality. -/
theorem nonordinal_run (pa : 0 < a) (i : Index a e) (ne : e < ι (alpha e)) :
    alpha a = omega0 ^ alpha e := by
  have upper := cmp (ppos _) i (ordinal_index _) ne
  exact le_antisymm (least upper.le) ((run_iff pa i).mpr le_rfl)

/-- The converse fails across zero even when the two exponents share a minus. -/
theorem opposite_signs (hb : b < 0) (pa : 0 < a) :
    Red (-2 : Surreal.{u}) (-1) ∧ ¬ Red b a := by
  constructor
  · apply cell_test.mpr
    exact ⟨by norm_num,(neg_lt_zero.mpr zero_lt_one).trans_le (nonneg _)⟩
  · intro h
    have l := (cell_test.mp h).2
    rw [(alpha_zero_iff b).mpr hb.le,emb_zero] at l
    exact pa.not_le l.le

/-- Clear the denominator in the 4/3 example. The equation is the
hypothesis, so the argument needs only the ordered ring operations. -/
theorem four_thirds (h : 3 * a = 4 * omegaMap (-1)) :
    Index a (-1) ∧ Red (omegaMap (-1)) a ∧ a < 1 := by
  have p : 0 < omegaMap (-1 : Surreal.{u}) := om_pos _
  apply infinitesimal_interval <;> linarith

end Dissertation.Passing

#print axioms Dissertation.Passing.passing_two
#print axioms Dissertation.Passing.nonordinal_run
#print axioms Dissertation.Passing.opposite_signs
#print axioms Dissertation.Passing.four_thirds
