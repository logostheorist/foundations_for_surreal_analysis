import SurrealAnalysis.Reduction.Chains
import SurrealAnalysis.Passing.Passing

/-! B187. Endpoint correction for full reduction. -/
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.ChainReview Dissertation.B045
local notation "ι" => Ordinal.toSurreal
variable {x y a b : Surreal.{u}} {s r : ℝ}

/-- After loss of the shared minus, only the upper endpoint can rescue reduction.
This statement about the two clauses does not assume admissibility. -/
theorem endpoint_rescue (lt : x < y) (loss : ¬ Passing.Red x y) :
    Red (x,s) (y,r) ↔ y = ι (alpha x) ∧ ¬ dyadic r := by
  constructor
  · rintro ⟨_,m|⟨f,n⟩⟩
    · exact (loss ⟨lt,m⟩).elim
    · have h : y ≤ ι (alpha x) := by
        rw [follows_same lt f]
        exact major y
      exact ⟨h.eq_of_not_lt fun t => loss (Passing.cell_test.mpr ⟨lt,t⟩),n⟩
  · rintro ⟨rfl,n⟩
    exact ⟨lt,Or.inr ⟨follows_ordinal lt rfl,n⟩⟩

/-- For admissible pairs an ordinal upper endpoint forces a nondyadic
coefficient. The lower coefficient is immaterial. -/
theorem full_failure (lt : x < y) (ok : Allowed (y,r)) :
    ¬ Red (x,s) (y,r) ↔ ι (alpha x) < y := by
  constructor
  · intro fail
    have loss : ¬ Passing.Red x y := fun m => fail ⟨lt,Or.inl m.2⟩
    exact lt_of_not_ge fun h => by
      have e := h.eq_of_not_lt fun t => loss (Passing.cell_test.mpr ⟨lt,t⟩)
      exact fail ((endpoint_rescue lt loss).mpr ⟨e,ok.2 _ e⟩)
  · intro h red
    have loss : ¬ Passing.Red x y := fun m => h.asymm (Passing.cell_test.mp m).2
    exact h.ne ((endpoint_rescue lt loss).mp red).1.symm

/-- The forbidden translations for full reduction have an open left endpoint. -/
theorem full_translation (lt : b < a) (c : Surreal.{u}) (ok : Allowed (a+c,r)) :
    ¬ Red (b+c,s) (a+c,r) ↔ ∃ d : Ordinal.{u}, ι d - a < c ∧ c ≤ ι d - b := by
  rw [full_failure (add_lt_add_right lt c) ok]
  constructor
  · intro h
    exact ⟨alpha (b+c),sub_lt_iff_lt_add'.mpr h,le_sub_iff_add_le'.mpr (major _)⟩
  · rintro ⟨d,l,u⟩
    exact (toSurreal.monotone (least (le_sub_iff_add_le'.mp u))).trans_lt
      (sub_lt_iff_lt_add'.mp l)

end Dissertation.Phase2.Reduction
