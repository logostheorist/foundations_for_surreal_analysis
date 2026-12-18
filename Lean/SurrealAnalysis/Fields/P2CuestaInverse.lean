import SurrealAnalysis.Cuts.BirthdayCuts

/-!
Conway's inverse construction for a positive input. Work entirely in the
ordered ring supplied by Mathlib. Earlier reciprocals give an affine step.
All finite iterations from zero form a small set. Splitting it by the sign
of x*b - 1 makes every Left and Right product option fall on the desired
side of one. We only need to classify the steps used in these comparisons.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Inverse
open Dissertation.B060 (length)
open Dissertation.SurdReview (Sides Between Presents)
open Dissertation.B025 (Separated small_value stage_small)

variable {x y a b : Surreal.{u}} {U : Set Surreal.{u}}

/-- A new candidate c solves the linear equation for the product option. -/
def Closed (x : Surreal.{u}) (U : Set Surreal.{u}) : Prop :=
  ∀ a, length a < length x → 0 < a → ∀ b ∈ U, ∃ c ∈ U, a*c + x*b - a*b = 1

theorem candidates (x : Surreal.{u})
    (ih : ∀ a, length a < length x → 0 < a → ∃ d, a*d = 1) :
    ∃ U : Set Surreal.{u}, Small.{u} U ∧ 0 ∈ U ∧ Closed x U := by
  let E := {a : Surreal.{u} | length a < length x ∧ 0 < a}
  letI := stage_small E (length x) fun _ h => h.1
  let e := equivShrink.{u} E
  let val (i : Shrink.{u} E) := (e.symm i).val
  have inv (i : Shrink.{u} E) : ∃ d, val i * d = 1 :=
    ih _ (e.symm i).property.1 (e.symm i).property.2
  let step (i : Shrink.{u} E) (b : Surreal.{u}) := b + (inv i).choose * (1 - x*b)
  let run (w : List (Shrink.{u} E)) := w.foldr step 0
  refine ⟨Set.range run, small_range _, ⟨[],rfl⟩, ?_⟩
  rintro a h ha b ⟨w,rfl⟩
  let i := e ⟨a,h,ha⟩
  have ed : a * (inv i).choose = 1 := by
    have ev : val i = a := by simp [val,i]
    exact ev ▸ (inv i).choose_spec
  refine ⟨step i (run w),⟨i :: w,rfl⟩,?_⟩
  dsimp only [step]
  rw [mul_add, ← mul_assoc, ed, one_mul]
  ring

def trial (x : Surreal.{u}) (U : Set Surreal.{u}) : Sides.{u} :=
  ⟨{b ∈ U | x*b < 1}, {b ∈ U | 1 < x*b}⟩

theorem trial_sep (hx : 0 < x) (U : Set Surreal.{u}) : Separated (trial x U) :=
  fun _ hl _ hr => lt_of_mul_lt_mul_left (hl.2.trans hr.2) hx.le

theorem trial_value (hx : 0 < x) (sm : Small.{u} U) (hz : 0 ∈ U) :
    ∃ y, Presents (trial x U) y ∧ 0 < y := by
  letI : Small.{u} (trial x U).L := small_subset (s := U) (fun _ h => h.1)
  letI : Small.{u} (trial x U).R := small_subset (s := U) (fun _ h => h.1)
  obtain ⟨y,p,_⟩ := small_value (trial_sep hx U)
  exact ⟨y,p,p.1.1 0 ⟨hz,by simp⟩⟩

theorem left_option (hx : 0 < x) (cl : Closed x U) (hy : Between (trial x U) y)
    (he : length a < length x)
    (h : a < x ∧ b ∈ (trial x U).L ∨ x < a ∧ b ∈ (trial x U).R) :
    a*y + x*b - a*b < 1 := by
  rcases le_or_gt a 0 with ha|ha
  · rcases h with ⟨_,hb⟩|⟨k,_⟩
    · have ay := mul_le_mul_of_nonpos_left (hy.1 _ hb).le ha
      linarith only [ay,hb.2]
    · exact (not_lt_of_ge ha (hx.trans k)).elim
  obtain ⟨c,hc,ec⟩ := cl a he ha b (h.elim (fun t => t.2.1) (fun t => t.2.1))
  have high : 1 < x*c := by
    rcases h with ⟨k,hb⟩|⟨k,hb⟩
    · have bc := lt_of_mul_lt_mul_left (show a*b < a*c by linarith only [ec,hb.2]) ha.le
      linarith only [ec, mul_pos (sub_pos.mpr k) (sub_pos.mpr bc)]
    · have cb := lt_of_mul_lt_mul_left (show a*c < a*b by linarith only [ec,hb.2]) ha.le
      linarith only [ec, mul_pos (sub_pos.mpr k) (sub_pos.mpr cb)]
  have ay := mul_lt_mul_of_pos_left (hy.2 c ⟨hc,high⟩) ha
  linarith only [ay,ec]

theorem right_option (hx : 0 < x) (cl : Closed x U) (hy : Between (trial x U) y)
    (he : length a < length x)
    (h : a < x ∧ b ∈ (trial x U).R ∨ x < a ∧ b ∈ (trial x U).L) :
    1 < a*y + x*b - a*b := by
  rcases le_or_gt a 0 with ha|ha
  · rcases h with ⟨_,hb⟩|⟨k,_⟩
    · have ay := mul_le_mul_of_nonpos_left (hy.2 _ hb).le ha
      linarith only [ay,hb.2]
    · exact (not_lt_of_ge ha (hx.trans k)).elim
  obtain ⟨c,hc,ec⟩ := cl a he ha b (h.elim (fun t => t.2.1) (fun t => t.2.1))
  have low : x*c < 1 := by
    rcases h with ⟨k,hb⟩|⟨k,hb⟩
    · have cb := lt_of_mul_lt_mul_left (show a*c < a*b by linarith only [ec,hb.2]) ha.le
      linarith only [ec, mul_pos (sub_pos.mpr k) (sub_pos.mpr cb)]
    · have bc := lt_of_mul_lt_mul_left (show a*b < a*c by linarith only [ec,hb.2]) ha.le
      linarith only [ec, mul_pos (sub_pos.mpr k) (sub_pos.mpr bc)]
  have ay := mul_lt_mul_of_pos_left (hy.1 c ⟨hc,low⟩) ha
  linarith only [ay,ec]

end Dissertation.Phase2.Cuesta.Inverse
