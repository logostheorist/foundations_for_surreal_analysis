import SurrealAnalysis.Fields.P2CuestaField
import SurrealAnalysis.Gaps.Operators

/-!
§2.4.1. Size of realization intervals. The ordinal family uses surreal
field arithmetic throughout, including the addition of 2 in the denominator.
Large means failure of smallness at the universe of the birthdays.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length le_length)
open Dissertation.B025 Dissertation.SurdReview
open Ordinal (toSurreal)
variable {A : Sides.{u}} {a b : Surreal.{u}}

def realizations (A : Sides.{u}) := {x | Between A x}

theorem ordinal_nonneg (i : Ordinal.{u}) : 0 ≤ toSurreal i :=
  Dissertation.B049.emb_zero ▸ toSurreal.monotone (Ordinal.zero_le i)

def interior (a b : Surreal.{u}) (i : Ordinal.{u}) : Surreal.{u} :=
  a + (b-a)/(toSurreal i + 2)

theorem denominator (i : Ordinal.{u}) : (1 : Surreal.{u}) < toSurreal i + 2 :=
  one_lt_two.trans_le (le_add_of_nonneg_left (ordinal_nonneg i))

theorem interior_between (h : a < b) (i : Ordinal.{u}) :
    a < interior a b i ∧ interior a b i < b := by
  have p := sub_pos.mpr h
  refine ⟨lt_add_of_pos_right _ (div_pos p (zero_lt_one.trans (denominator i))),?_⟩
  exact (add_lt_add_left (div_lt_self p (denominator i)) a).trans_eq (add_sub_cancel _ _)

theorem interior_decreasing (h : a < b) : StrictAnti (interior a b) :=
  fun i _ lt => add_lt_add_left (div_lt_div_of_pos_left (sub_pos.mpr h)
    (zero_lt_one.trans (denominator i)) (add_lt_add_right (toSurreal.strictMono lt) 2)) _

theorem proper_interval (ha : Between A a) (hb : Between A b) (h : a < b) :
    ¬ Small.{u} (realizations A) := by
  intro sm
  let f : Ordinal.{u} → realizations A := fun i => ⟨interior a b i,
    fun _ hl => (ha.1 _ hl).trans (interior_between h i).1,
    fun _ hr => (interior_between h i).2.trans (hb.2 _ hr)⟩
  exact not_injective_of_ordinal_of_small f
    (fun _ _ e => (interior_decreasing h).injective (congrArg Subtype.val e))

theorem filling (A : Sides.{u}) :
    realizations A = ∅ ∨ (∃ a, realizations A = {a}) ∨ ¬ Small.{u} (realizations A) := by
  by_cases h : (realizations A).Subsingleton
  · by_cases k : (realizations A).Nonempty
    · obtain ⟨a,ha⟩ := k
      exact .inr (.inl ⟨a,h.eq_singleton_of_mem ha⟩)
    · exact .inl (not_ne_iff.mp (mt Set.nonempty_iff_ne_empty.mpr k))
  obtain ⟨a,ha,b,hb,n⟩ := Set.not_subsingleton_iff.mp h
  exact .inr (.inr ((lt_or_gt_of_ne n).elim (proper_interval ha hb) (proper_interval hb ha)))

theorem empty_test (A : Sides.{u}) :
    realizations A = ∅ ↔ (close A).L ∪ (close A).R = Set.univ := by
  rw [Set.eq_univ_iff_forall,← Set.not_nonempty_iff_eq_empty]
  exact empty_iff

theorem ordinals_no_realization :
    let A : Sides.{u} := ⟨Set.range toSurreal,∅⟩
    Separated A ∧ A.L ∪ A.R ≠ Set.univ ∧ realizations A = ∅ := by
  intro A
  refine ⟨fun _ _ _ h => False.elim h,?_, Set.eq_empty_of_forall_not_mem ?_⟩
  · intro e
    have m : (-1 : Surreal.{u}) ∈ A.L ∪ A.R := e.symm ▸ Set.mem_univ _
    obtain ⟨i,hi⟩ := m.resolve_right (Set.not_mem_empty _)
    exact (neg_lt_zero.mpr zero_lt_one).not_le ((ordinal_nonneg i).trans_eq hi)
  · intro x h
    exact (h.1 _ ⟨length x,rfl⟩).not_le (le_length x)

end Dissertation.Phase2.Cuesta
