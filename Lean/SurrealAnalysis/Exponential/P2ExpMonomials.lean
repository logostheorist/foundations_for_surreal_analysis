import SurrealAnalysis.Exponential.P2ExpPure
import SurrealAnalysis.Exponential.P2ExpOnto
import SurrealAnalysis.Nested.P2NestedExp

/-! Finite changes of input preserve the Archimedean class of exp.
Truncation at the unit scale therefore gives the inverse on monomials. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Cuesta
open scoped Dissertation.Phase2.Cuesta
variable {x y : Surreal.{u}}

theorem finite_shift (d : Dom (x-y) 1) : Dom (candidate x) (candidate y) := by
  rcases le_or_gt x y with h|h
  · apply Dom.of_le
    rw [abs_of_pos (exponential.1 _),abs_of_pos (exponential.1 _)]
    exact exponential.2.1.monotone h
  obtain ⟨k,hk⟩ := d
  rw [abs_of_pos (sub_pos.mpr h),abs_one,mul_one] at hk
  obtain ⟨r,hr,g⟩ := lower_bound (sub_pos.mpr h)
    (show Bounded (x-y) from ⟨k,by simpa using hk⟩)
  obtain ⟨n,hn⟩ := (odd_event g).exists
  have a := bounds taylor_bounds h.ne' (canonical_good taylor_bounds x)
    (canonical_good taylor_bounds y) (by
      rw [← neg_sub x y]
      exact in_neg (sub_pos.mpr h) (n := n) ((real_pos hr).trans hn))
    (a := oddSum (x-y) n)
  have t := (mul_lt_mul_of_pos_left hn (exponential.1 x)).trans a
  have v := (lt_div_iff₀ (real_pos hr)).mpr t
  obtain ⟨m,hm⟩ := real_dom.{u} r⁻¹
  rw [map_inv₀,abs_of_pos (inv_pos.mpr (real_pos hr)),abs_one,mul_one] at hm
  refine ⟨m,?_⟩
  rw [abs_of_pos (exponential.1 x),abs_of_pos (exponential.1 y),mul_comm]
  exact v.le.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hm (exponential.1 y).le)

theorem log_pure_scale (e : Scale.{u}) : PurelyInfinite (logValue e.val) := by
  let z := logValue e.val
  let j := unitScale.weak.trunc z
  have c : Dom (j-z) 1 := by
    rw [← unit_val]
    exact unitScale.weak.close z
  have p : PurelyInfinite j := pure_iff_trunc.mpr
    (unitScale.weak.unique (unitScale.weak.simple z) (by rw [sub_self]; exact unitScale.weak.zero))
  obtain ⟨f,hf⟩ := pure_scale p
  have hz : candidate z = e.val := exp_log onto e.pos
  have l := finite_shift c
  have r := finite_shift (x := z) (y := j) (by simpa only [Dom,abs_sub_comm z j] using c)
  rw [hf,hz] at l r
  have eq : j = z := exponential.2.1.injective
    (hf.trans ((congrArg Scale.val (Scale.unique l r)).trans hz.symm))
  change PurelyInfinite z
  rw [← eq]
  exact p

theorem native_data : Truncations.ExpData candidate.{u} := by
  refine ⟨exponential.2.1,at_zero,fun _ => ?_⟩
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨e,t⟩ := pure_scale h
    exact ⟨e,t.symm⟩
  rintro ⟨e,rfl⟩
  exact ⟨_,log_pure_scale e,exp_log onto e.pos⟩

end Dissertation.Phase2.Compounds.Exponential

namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Compounds.Exponential

theorem candidate_ressayre (x : Surreal.{u}) :
    ∃! f : Set.Iio (nu x) → Surreal.{u},
      StrictAnti f ∧ ∀ i, PurelyInfinite (f i) ∧ candidate (f i) = omegaMap ((form x).exponent i) :=
  native_data.ressayre x

theorem candidate_nested_order :
    IsPartialOrder {x : Surreal.{u} // x ≠ 0} (fun a b => expRelated candidate a.val b.val) :=
  theorem_eight native_data

end Dissertation.Phase2.Truncations
