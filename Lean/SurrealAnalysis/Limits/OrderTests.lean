import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! B084. Optional formulations for discussion in a single ordered field.
From the package root run
  lake build SurrealAnalysis.Limits.OrderTests
The displayed tests use only the ordered ring language and the indicated
function symbol. In particular the witness t/2 used in one proof does not
occur in the corresponding formula. -/
namespace Dissertation.OrderTests
variable {K : Type*} [LinearOrderedField K] {F : K → K}

/-- The quantifier-free matrix tests the two endpoints, with no variable
remaining to range over the interval after the radius is chosen. -/
def Endpoints (F : K → K) (x : K) :=
  ∀ s > 0, ∃ t > 0, F x - s < F (x-t) ∧ F (x+t) < F x + s

theorem endpoints_iff (mono : Monotone F) (x : K) :
    Endpoints F x ↔
    ∀ s > 0, ∃ d > 0, ∀ y, |x-y| < d → |F x - F y| < s := by
  constructor
  · intro h s hs
    obtain ⟨t,ht,lo,hi⟩ := h s hs
    refine ⟨t,ht,fun y hy => ?_⟩
    obtain ⟨l,r⟩ := abs_sub_lt_iff.mp hy
    have a := lo.trans_le (mono (show x-t ≤ y by linarith))
    have b := (mono (show y ≤ x+t by linarith)).trans_lt hi
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  · intro h s hs
    obtain ⟨d,hd,w⟩ := h s hs
    have a : |x-(x-d/2)| < d := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have b : |x-(x+d/2)| < d := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    exact ⟨d/2,half_pos hd,sub_lt_comm.mp (abs_sub_lt_iff.mp (w _ a)).1,
      sub_lt_iff_lt_add'.mp (abs_sub_lt_iff.mp (w _ b)).2⟩

/-- A prescribed output radius is stronger than a bare failure of continuity.
In the omega case this is a consequence of the previously stated jump. -/
def RightJump (F : K → K) (x : K) :=
  ∀ t > 0, ∃ y, x < y ∧ y < x+t ∧ F x + F x < F y

theorem rightJump_of_double (jump : ∀ x y, x < y → F x * 2 < F y) (x : K) :
    RightJump F x := by
  intro t ht
  have h : x < x+t/2 := lt_add_of_pos_right _ (half_pos ht)
  exact ⟨x+t/2,h,by linarith,by rw [← mul_two]; exact jump _ _ h⟩

theorem rightJump_discontinuous {x : K} (p : 0 < F x) (h : RightJump F x) :
    ¬ (∀ s > 0, ∃ d > 0, ∀ y, |x-y| < d → |F x - F y| < s) := by
  intro cont
  obtain ⟨d,hd,w⟩ := cont _ p
  obtain ⟨y,xy,yd,fy⟩ := h d hd
  have near : |x-y| < d := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have := (abs_sub_lt_iff.mp (w y near)).2
  linarith

#print axioms endpoints_iff
#print axioms rightJump_of_double
#print axioms rightJump_discontinuous
end Dissertation.OrderTests
