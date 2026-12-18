import SurrealAnalysis.BirthdayFields.P2CuestaSupportOrder

/-! A geometric series formed *inside* an epsilon field contains every
finite product from a given family of infinitesimal scales.
We prove positivity directly from convolution and the reciprocal equation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

open Dissertation.B045 Dissertation.B047
open Dissertation.B045.Scale (coeff active)
open Ordinal _root_.Order
open scoped Classical NaturalOps
open Dissertation.Phase2.Summation
variable {D : Ordinal.{u}} {d e f : Scale.{u}}

theorem one_active (d : Scale.{u}) : d ∈ active 1 ↔ d.val = 1 := by
  constructor
  · intro h
    rw [← scale_value,(Facts.unit_exponent h).1,Dissertation.CutReview.om_zero]
  · intro h
    rw [← d.nonzero_iff,← h,Scale.coeff_one]
    exact one_ne_zero

theorem one_coeff_nonneg (d : Scale.{u}) : 0 ≤ coeff 1 d := by
  by_cases h : coeff 1 d = 0
  · exact h.ge
  rw [(Facts.unit_exponent (d.nonzero_iff.1 h)).2]
  exact zero_le_one

def BelowUnit (g : Surreal.{u}) : Prop := ∀ d ∈ active g, d.val < 1
def PositiveCoeffs (g : Surreal.{u}) : Prop := ∀ d ∈ active g, 0 < coeff g d

variable {g w : Surreal.{u}}

theorem geometric_identity (s : BelowUnit g) : (1-g)⁻¹ = 1 + g*(1-g)⁻¹ := by
  have ne : 1-g ≠ 0 := fun h => (s unitScale (by
    rw [← sub_eq_zero.mp h,one_active,unit_val])).ne unit_val
  have id := mul_inv_cancel₀ ne
  rw [sub_mul,one_mul] at id
  exact sub_eq_iff_eq_add.mp id

theorem earlier_wf (w : Surreal.{u}) :
    WellFounded (fun d e : active w => earlier d.val e.val) := support_decreasing w

theorem geometric_positive (a : PositiveCoeffs g) (s : BelowUnit g)
    (hw : w = 1 + g*w) : PositiveCoeffs w := by
  have pc : ∀ d : active w, 0 < coeff w d.val := by
    intro d
    induction d using (earlier_wf w).induction with
    | h d ih =>
      apply lt_of_le_of_ne _ (d.val.nonzero_iff.2 d.property).symm
      rw [congrArg coeff hw,Scale.coeff_add,Pi.add_apply,convolution]
      apply add_nonneg (one_coeff_nonneg _)
      apply Finset.sum_nonneg
      intro p hp
      obtain ⟨l,r,e⟩ := (finite_fiber _ _ _).mem_toFinset.1 hp
      have b : d.val.val < p.2.val := e ▸ (mul_lt_of_lt_one_left p.2.pos (s _ l))
      exact mul_nonneg (a _ l).le (ih ⟨_,r⟩ b).le
  exact fun d h => pc ⟨d,h⟩

theorem geometric_unit (a : PositiveCoeffs g) (b : PositiveCoeffs w)
    (hw : w = 1 + g*w) : active 1 ⊆ active w := by
  intro d hd
  apply d.nonzero_iff.1
  rw [hw,Scale.coeff_add,Pi.add_apply,(Facts.unit_exponent hd).2,convolution]
  apply ne_of_gt
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply Finset.sum_nonneg
  intro p hp
  obtain ⟨l,r,_⟩ := (finite_fiber _ _ _).mem_toFinset.1 hp
  exact mul_nonneg (a _ l).le (b _ r).le

theorem geometric_push (a : PositiveCoeffs g) (b : PositiveCoeffs w)
    (hw : w = 1 + g*w) (l : e ∈ active g) (r : f ∈ active w) :
    scaleProduct e f ∈ active w := by
  apply Scale.nonzero_iff _ |>.1
  rw [hw,Scale.coeff_add,Pi.add_apply,convolution]
  apply ne_of_gt
  apply add_pos_of_nonneg_of_pos (one_coeff_nonneg _)
  apply Finset.sum_pos'
  · intro p hp
    obtain ⟨v,u,_⟩ := (finite_fiber _ _ _).mem_toFinset.1 hp
    exact mul_nonneg (a _ v).le (b _ u).le
  · exact ⟨(e,f), (finite_fiber _ _ _).mem_toFinset.2 ⟨l,r,rfl⟩,mul_pos (a _ l) (b _ r)⟩

structure SupportMonoid (w : Surreal.{u}) : Prop where
  unit : active 1 ⊆ active w
  product : ∀ e ∈ active w, ∀ f ∈ active w, scaleProduct e f ∈ active w

theorem geometric_monoid (a : PositiveCoeffs g) (s : BelowUnit g)
    (hw : w = 1 + g*w) : SupportMonoid w ∧ active g ⊆ active w := by
  have b := geometric_positive a s hw
  have u := geometric_unit a b hw
  have closed (t : active w) : ∀ f ∈ active w, scaleProduct t.val f ∈ active w := by
    induction t using (earlier_wf w).induction with
    | h t ih =>
      intro f k
      have m := t.property
      have n := (congrArg (fun v => t.val ∈ active v) hw).mp m
      rcases active_add _ _ n with l|r
      · have e : t.val = unitScale := Scale.ext_val (((one_active _).1 l).trans unit_val.symm)
        rw [e,scale_unit_mul]
        exact k
      obtain ⟨d,l,e,r,h⟩ := product_support r
      have lt : t.val.val < e.val := h ▸ mul_lt_of_lt_one_left e.pos (s _ l)
      have eq : scaleProduct t.val f = scaleProduct d (scaleProduct e f) :=
        Scale.ext_val (show t.val.val * f.val = d.val * (e.val * f.val) from
          by rw [← h,mul_assoc])
      rw [eq]
      exact geometric_push a b hw l (ih ⟨_,r⟩ lt _ k)
  refine ⟨⟨u,fun d hd => closed ⟨d,hd⟩⟩,?_⟩
  intro d l
  have eq : scaleProduct d unitScale = d := Scale.ext_val
    (show d.val * unitScale.val = d.val by rw [unit_val,mul_one])
  rw [← eq]
  exact geometric_push a b hw l (u ((one_active _).2 unit_val))

end Dissertation.Phase2.Cuesta.Ehrlich
