import SurrealAnalysis.Exponential.P2ExpCorners
import SurrealAnalysis.Exponential.P2LogFactor

/-! Global addition for the cut exponential and its inverse laws. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta NormalForm Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Dissertation.B060 (length)
open scoped Dissertation.Phase2.Cuesta
variable {x y z a b : Surreal.{u}}
local notation "E" => candidate

theorem translated (i : Previous x y) (p : Prior z x) :
    Step (E (z+y)) (E x*E y) ((x+y)-(z+y)) ∧
    Step (E x*E y) (E (z+y)) ((z+y)-(x+y)) := by
  rw [i z p,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact ⟨(step_exp p.2).scale (exponential.1 y),(step_exp p.2.symm).scale (exponential.1 y)⟩

theorem sum_comparison
    (i : Previous x y) (j : Previous y x) :
    Extends (E (x+y)) (E x * E y) := by
  have p := Arithmetic.sum_uniform (canonical_presents x) (canonical_presents y)
  obtain ⟨xl,xr⟩ := canonical_sets x
  obtain ⟨yl,yr⟩ := canonical_sets y
  have l : Small.{u} (Arithmetic.sum (canonical x) (canonical y) x y).L := by
    dsimp [Arithmetic.sum]
    exact small_union _ _
  have r : Small.{u} (Arithmetic.sum (canonical x) (canonical y) x y).R := by
    dsimp [Arithmetic.sum]
    exact small_union _ _
  have e := solution _ _ p l r
  rw [← sides_eq p] at e
  apply simplest e
  have both (z) (hz : z ∈ (Arithmetic.sum (canonical x) (canonical y) x y).L ∪
      (Arithmetic.sum (canonical x) (canonical y) x y).R) :
      Step (E z) (E x*E y) (x+y-z) ∧ Step (E x*E y) (E z) (z-(x+y)) := by
    rcases hz with (⟨a,h,rfl⟩|⟨a,h,rfl⟩)|(⟨a,h,rfl⟩|⟨a,h,rfl⟩)
    · exact translated i h.1
    · dsimp only
      rw [add_comm x a,add_comm x y,mul_comm]
      exact translated j h.1
    · exact translated i h.1
    · dsimp only
      rw [add_comm x a,add_comm x y,mul_comm]
      exact translated j h.1
  constructor
  · rintro _ (rfl|⟨z,k,w,m,rfl⟩)
    · exact mul_pos (exponential.1 _) (exponential.1 _)
    exact (both z k).1 w m
  rintro _ ⟨z,k,w,m,rfl⟩
  exact (lt_div_iff₀ m.1).mpr ((both z k).2 w m)

theorem ratio_swap (x y : Surreal.{u}) : Ratio y x = Ratio x y := by
  unfold Ratio
  rw [add_comm,mul_comm]

theorem corner_ratio (x y a b : Surreal.{u}) :
    Arithmetic.corner (E x) (E y) a b / (E x*E y) = 1-(1-a/E x)*(1-b/E y) := by
  have px := (exponential.1 x).ne'
  have py := (exponential.1 y).ne'
  unfold Arithmetic.corner
  field_simp
  ring

theorem product_comparison (i : Previous x y) (j : Previous y x) :
    Extends (E x * E y) (E (x+y)) := by
  have p := mul_pos (exponential.1 x) (exponential.1 y)
  have r : 0 < Ratio x y := div_pos (exponential.1 _) p
  apply simplest (Arithmetic.product_uniform (canonical_good taylor_bounds x)
    (canonical_good taylor_bounds y))
  constructor
  · rintro _ ⟨a,b,⟨m,n⟩|⟨m,n⟩,rfl⟩ <;>
      rw [← div_lt_div_right p,corner_ratio]
    · have l := low_option i m
      have u := low_option j n
      rw [ratio_swap x y] at u
      change _ < Ratio x y
      linarith only [between_squares (sub_nonneg.mpr l.2.1.le) (sub_nonneg.mpr u.2.1.le)
        l.square u.square]
    have l := high_option i m
    have u := high_option j n
    rw [ratio_swap x y] at u
    change _ < Ratio x y
    linarith only [between_squares (sub_nonneg.mpr l.1.le) (sub_nonneg.mpr u.1.le)
      (l.square r) (u.square r)]
  rintro _ ⟨a,b,⟨m,n⟩|⟨m,n⟩,rfl⟩ <;>
    rw [← div_lt_div_right p,corner_ratio] <;> change Ratio x y < _
  · have u := high_option j n
    rw [ratio_swap x y] at u
    linarith only [mixed_bound (low_option i m) u]
  have l := low_option j n
  rw [ratio_swap x y] at l
  linarith only [mixed_bound l (high_option i m)]

open Ordinal _root_.Order in
theorem addition (x y : Surreal.{u}) : E (x+y) = E x * E y := by
  induction x using (InvImage.wf length wellFounded_lt).induction generalizing y with
  | h x ix =>
    induction y using (InvImage.wf length wellFounded_lt).induction with
    | h y iy =>
      have i : Previous x y := fun z p => ix z (prior_shorter p) y
      have j : Previous y x := by
        intro z p
        rw [add_comm,mul_comm]
        exact iy z (prior_shorter p)
      have u := sum_comparison i j
      have v := product_comparison i j
      by_contra ne
      exact (prior_shorter (show Prior (E (x+y)) (E x * E y) from ⟨u,ne⟩)).not_le v.1

def positiveIso : Surreal.{u} ≃o {x : Surreal.{u} // 0 < x} where
  toFun x := ⟨candidate x,exponential.1 x⟩
  invFun x := logValue x.val
  left_inv x := exponential.2.1.injective (exp_log onto (exponential.1 x))
  right_inv x := Subtype.ext (exp_log onto x.property)
  map_rel_iff' := exponential.2.1.le_iff_le

theorem positiveIso_mul (x y : Surreal.{u}) :
    (positiveIso (x+y)).val = (positiveIso x).val * (positiveIso y).val :=
  addition x y

theorem inverse_product (p : 0 < x) (q : 0 < y) :
    logValue (x*y) = logValue x + logValue y :=
  log_product addition p q

theorem inverse_factor (p : 0 < x) :
    ∃ (e : Scale.{u}) (t : Surreal.{u}), e.val = omegaMap (ind x) ∧
      0 < Scale.coeff x e ∧ Infinitesimal t ∧ 0 < 1 + t ∧
      x = e.val * real (Scale.coeff x e) * (1 + t) ∧
      logValue x = logValue (omegaMap (ind x)) + real (Real.log (Scale.coeff x e)) +
        logValue (1 + t) := log_factor addition p

end Dissertation.Phase2.Compounds.Exponential
