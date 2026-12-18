import SurrealAnalysis.Majorants.Equality

/-! B133 proposal. Test the first reduction using an actual shared
minus in the birthday addresses. End markers are distinct from minus. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B049 Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal le_length)
local notation "ι" => Ordinal.toSurreal

def SharedMinus (x y : Surreal.{u}) : Prop :=
  ∃ i, (word x).sym i = 0 ∧ (word y).sym i = 0 ∧
    ∀ j < i, (word x).sym j = (word y).sym j

theorem first_plus (x : Surreal.{u}) {j} (h : j < alpha x) : (word x).sym j = 2 := by
  rw [symbol,if_pos (h.trans_le (least (le_length x))),if_pos ((initial_run x).1 j h)]

theorem first_minus (x : Surreal.{u}) (h : x < ι (alpha x)) : (word x).sym (alpha x) = 0 := by
  have l : alpha x < length x := by
    refine (least (le_length x)).lt_of_ne ?_
    intro e
    obtain ⟨z,xz,_,hz⟩ := earlier_between h (e.symm.trans (length_ordinal _).symm)
    exact hz.not_le (e ▸ least (xz.le.trans (le_length z)))
  rw [symbol,if_pos l,if_neg (initial_run x).2]

theorem minus_limit (x : Surreal.{u}) {i} (h : (word x).sym i = 0) :
    alpha x ≤ i ∧ x < ι (alpha x) := by
  have l := le_of_not_gt (fun lt => (by decide : (2:ℕ) ≠ 0) ((first_plus x lt).symm.trans h))
  refine ⟨l,(major x).lt_of_ne ?_⟩
  intro e
  have t : length x = alpha x := (congrArg length e).trans (length_ordinal _)
  rw [symbol,if_neg (not_lt_of_ge (t.le.trans l))] at h
  cases h

theorem shared_cell {x y : Surreal.{u}} (xy : x < y) :
    SharedMinus x y ↔ ¬ ∃ a : Ordinal.{u}, x ≤ ι a ∧ ι a ≤ y := by
  constructor
  · rintro ⟨i,_,hi',same⟩ ⟨a,hx,hy⟩
    obtain ⟨l,lt⟩ := minus_limit y hi'
    have b := toSurreal.lt_iff_lt.mp (hy.trans_lt lt)
    have h := (least hx).trans_lt b
    have e := (same _ (h.trans_le l)).trans (first_plus y h)
    have ne : (word x).sym (alpha x) ≠ 2 := by
      rw [symbol]
      split
      · rw [if_neg (initial_run x).2]; decide
      · decide
    exact ne e
  · intro h
    have l : y < ι (alpha x) := lt_of_not_ge (fun hy => h ⟨_,major x,hy⟩)
    have e := le_antisymm (mono xy.le) (least l.le)
    refine ⟨alpha x,first_minus x (xy.trans l),?_,?_⟩
    · rw [e] at l ⊢
      exact first_minus y l
    · intro j hj
      rw [first_plus x hj,first_plus y (hj.trans_eq e)]

theorem translated_failure {a b : Surreal.{u}} (ba : b < a) (c : Surreal.{u}) :
    ¬ SharedMinus (b+c) (a+c) ↔ ∃ d : Ordinal.{u}, ι d - a ≤ c ∧ c ≤ ι d - b := by
  rw [shared_cell (add_lt_add_right ba c),not_not]
  simp only [sub_le_iff_le_add',le_sub_iff_add_le',and_comm]

end Dissertation.SurdReview
