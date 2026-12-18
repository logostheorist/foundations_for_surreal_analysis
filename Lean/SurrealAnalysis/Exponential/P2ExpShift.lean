import SurrealAnalysis.Exponential.P2ExpMonomials
import SurrealAnalysis.Fields.P2Arithmetic

/-! Transfer Taylor inequalities across finite displacements of a
purely infinite input. The induction hypotheses need only pure inputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Dissertation.B025
open Dissertation.B060 (length)
open Cuesta
open scoped Dissertation.Phase2.Cuesta

variable {x y z d a b c : Surreal.{u}}

def Step (a b d : Surreal.{u}) : Prop := ∀ w ∈ factors d, a*w < b

theorem Step.move (s : Step a b d) (g : ¬ Dom d 1) (pa : 0 < a)
    (pc : 0 < c) (m : Dom c a) : Step c b d := by
  intro w hw
  obtain ⟨k,hk⟩ := m
  rw [abs_of_pos pc,abs_of_pos pa] at hk
  obtain ⟨v,hv,l⟩ := infinite_factor_step g hw k
  refine (mul_le_mul_of_nonneg_right hk hw.1.le).trans_lt ?_
  rw [mul_comm (k : Surreal.{u}),mul_assoc,mul_comm (k : Surreal.{u})]
  exact (mul_le_mul_of_nonneg_left l pa.le).trans_lt (s v hv)

theorem Step.raise (s : Step a b d) (g : ¬ Dom d 1) (pa : 0 < a) (pb : 0 < b)
    (pc : 0 < c) (m : Dom b c) : Step a c d := by
  intro w hw
  obtain ⟨k,hk⟩ := m
  rw [abs_of_pos pb,abs_of_pos pc] at hk
  obtain ⟨v,hv,l⟩ := infinite_factor_step g hw k
  have q := (mul_le_mul_of_nonneg_left l pa.le).trans_lt (s v hv)
  rw [← mul_assoc,mul_comm _ (k : Surreal.{u})] at q
  exact lt_of_mul_lt_mul_left (q.trans_le hk) (Nat.cast_nonneg _)

theorem Step.double (s : Step a b d) (g : ¬ Dom d 1) (pa : 0 < a)
    {w} (hw : w ∈ factors d) : 2*(a*w) < b := by
  obtain ⟨v,hv,l⟩ := infinite_factor_step g hw 2
  have q := (mul_le_mul_of_nonneg_left l pa.le).trans_lt (s v hv)
  simpa only [Nat.cast_ofNat,← mul_assoc,mul_comm (a*w) 2] using q

theorem Step.scale (s : Step a b d) (p : 0 < c) : Step (a*c) (b*c) d := by
  intro w hw
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (s w hw) p

theorem step_exp (ne : x ≠ y) : Step (candidate x) (candidate y) (y-x) :=
  fun _ m => bounds taylor_bounds ne (canonical_good taylor_bounds x)
    (canonical_good taylor_bounds y) m

theorem dom_right (p : Dom a b) (c : Surreal.{u}) : Dom (a*c) (b*c) := by
  obtain ⟨k,h⟩ := p
  exact ⟨k,by rw [abs_mul,abs_mul,← mul_assoc]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)⟩

def Earlier (x y : Surreal.{u}) : Prop :=
  ∀ z, PurelyInfinite z → length z < length x →
    candidate (z+y) = candidate z * candidate y

theorem Earlier.compare (h : Earlier x y) (p : Prior z x) :
    Arch (candidate (z+y)) (candidate z * candidate y) := by
  let j := unitScale.weak.trunc z
  have c : Dom (j-z) 1 := by rw [← unit_val]; exact unitScale.weak.close z
  have l : Dom (z-j) 1 := by simpa only [Dom,abs_sub_comm z j] using c
  have hj : PurelyInfinite j := pure_iff_trunc.mpr
    (unitScale.weak.unique (unitScale.weak.simple z) (by rw [sub_self]; exact unitScale.weak.zero))
  have eq := h j hj ((unitScale.weak.shorter z).trans_lt (prior_shorter p))
  have u := finite_shift (x := z+y) (y := j+y) (by rwa [add_sub_add_right_eq_sub])
  have v := finite_shift (x := j+y) (y := z+y) (by rwa [add_sub_add_right_eq_sub])
  rw [eq] at u v
  exact ⟨u.trans (dom_right (finite_shift c) _),(dom_right (finite_shift l) _).trans v⟩

end Dissertation.Phase2.Compounds.Exponential
