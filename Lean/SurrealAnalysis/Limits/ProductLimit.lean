import SurrealAnalysis.Limits.Continuity
import SurrealAnalysis.Pairs.PowerAdd

/-! B032. Verify the proposed three tolerances and give a second, unconditional
proof of the product law on the quotient, where division is not an instance. -/
noncomputable section
universe u
namespace Dissertation.Limits
open Dissertation.SurdReview Dissertation.CutReview
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047

/-- Both the printed final bound and the actual error can exceed ε.
Squaring the two nonnegative errors tests the square-root tolerance. -/
theorem old_product_failure :
    let e : ℚ := 1/100
    let x : ℚ := 51/50
    let y : ℚ := 1
    1/6 + 1/6 + e/3 = 101/300 ∧ e < 101/300 ∧
    |x-1|^2 < e/3 ∧ |y-1|^2 < e/3 ∧
    |x-1| < 1/(3*(1+|(1:ℚ)|)) ∧ |y-1| < 1/(3*(1+|(1:ℚ)|)) ∧
    e < |x*y-1*1| := by
  norm_num
  rw [abs_of_pos (by norm_num : (0 : ℚ) < 1/50)]
  norm_num

section Estimate
variable {K : Type*} [LinearOrderedCommRing K]

theorem expand_error (x y l g : K) :
    |x*y-l*g| ≤ |l| * |y-g| + |g| * |x-l| + |x-l| * |y-g| := by
  have h : x*y-l*g = l*(y-g) + g*(x-l) + (x-l)*(y-g) := by ring
  rw [h,← abs_mul,← abs_mul,← abs_mul]
  exact (abs_add _ _).trans (add_le_add (abs_add _ _) le_rfl)

/-- The strict inequality comes from the mixed term even if a limit vanishes. -/
theorem three_terms {x y l g r s t : K} (xr : |x-l| < r) (yr : |y-g| < r)
    (xs : |x-l| < s) (yt : |y-g| < t) :
    |x*y-l*g| < |l| * t + |g| * s + r*r := by
  have hp := (abs_nonneg _).trans_lt xr
  have z : |x-l| * |y-g| < r*r :=
    (mul_le_mul_of_nonneg_right xr.le (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left yr hp)
  exact (expand_error x y l g).trans_lt (add_lt_add_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_left yt.le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left xs.le (abs_nonneg _))) z)

end Estimate

section Field
variable {K : Type*} [LinearOrderedField K]

def linearTol (ε z : K) := ε / (3 * (1 + |z|))

theorem linear_bound {ε : K} (he : 0 < ε) (z : K) :
    0 < linearTol ε z ∧ |z| * linearTol ε z < ε / 3 := by
  have h : 0 < 1 + |z| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have p : 0 < linearTol ε z := div_pos he (mul_pos (by norm_num) h)
  refine ⟨p,(mul_lt_mul_of_pos_right (lt_add_of_pos_left |z| (zero_lt_one : (0 : K) < 1)) p).trans_eq ?_⟩
  unfold linearTol
  rw [← div_div, mul_div_cancel₀ _ h.ne']

/-- r can be the positive square root of ε/3, or any smaller positive bound. -/
theorem corrected_bound {ε x y l g r : K} (he : 0 < ε) (hr : r*r ≤ ε/3)
    (xr : |x-l| < r) (yr : |y-g| < r)
    (xs : |x-l| < linearTol ε g) (yt : |y-g| < linearTol ε l) :
    |x*y-l*g| < |l| * linearTol ε l + |g| * linearTol ε g + r*r ∧
    |l| * linearTol ε l + |g| * linearTol ε g + r*r < ε := by
  refine ⟨three_terms xr yr xs yt,?_⟩
  have u := (linear_bound he l).2
  have v := (linear_bound he g).2
  linarith

end Field

/-- Choose a scale below the quotient of representative scales. This
does not assume that all nonzero surreal numbers have inverses in Lean. -/
theorem small_factor {k ε : Surreal.{u}} (hk : 0 < k) (he : 0 < ε) :
    ∃ r > 0, k*r < ε := by
  obtain ⟨d,hd,_⟩ := Scale.exists_scale hk.ne'
  obtain ⟨e,_,he'⟩ := Scale.exists_scale he.ne'
  obtain ⟨w,hw⟩ := onto (power e - power d - 1)
  have lt : (scaleProduct d w).val < e.val := by
    rw [← power_lt,power_add,hw]
    linarith
  refine ⟨w.val,w.pos,lt_of_not_ge fun h => ?_⟩
  exact Scale.smaller lt (he'.trans ((posDom he.le h).trans (times hd (Dom.refl w.val))))

/-- A single tolerance, capped by 1, suffices even in an ordered ring
provided the indicated small multiplier exists. -/
theorem one_tolerance {K : Type*} [LinearOrderedCommRing K] {x y l g h ε : K}
    (hh : h ≤ 1) (he : (|l|+|g|+1)*h ≤ ε)
    (u : |x-l| < h) (v : |y-g| < h) : |x*y-l*g| < ε := by
  apply (three_terms u v u v).trans_le
  apply le_trans _ he
  rw [add_mul,add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left ((abs_nonneg _).trans u.le) hh)

theorem product_delta {f g : Surreal.{u} → Surreal.{u}} {a l m : Surreal.{u}}
    (hf : PuncturedLimit f a l) (hg : PuncturedLimit g a m) :
    PuncturedLimit (fun x => f x * g x) a (l*m) := by
  intro ε he
  have pos : 0 < |l| + |m| + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_lt_one
  obtain ⟨r,hr,u⟩ := small_factor pos he
  have p := lt_min hr (zero_lt_one : (0 : Surreal.{u}) < 1)
  obtain ⟨d,hd,k⟩ := (hf _ p).both (hg _ p)
  have w := (mul_le_mul_of_nonneg_left (min_le_left r 1) pos.le).trans u.le
  exact ⟨d,hd,fun x hx => one_tolerance (min_le_right r 1) w (k x hx).1 (k x hx).2⟩

theorem product_limit {f g : Surreal.{u} → Surreal.{u}} {a l m : Surreal.{u}}
    (hf : Numeric f a l) (hg : Numeric g a m) :
    Numeric (fun x => f x * g x) a (l*m) :=
  deltaep.mpr (product_delta (deltaep.mp hf) (deltaep.mp hg))
end Dissertation.Limits
