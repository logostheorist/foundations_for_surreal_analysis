import SurrealAnalysis.Gaps.P2CuestaGapExclusive
import SurrealAnalysis.NormalForms.P2CuestaDecomposition

/-! The named Conway sections. Reciprocal comparison concerns positive
numbers. All nonpositive numbers belong to the lower side. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview
variable {x : Surreal.{u}}

theorem reflect_on : reflectGap onCut.{u} = off :=
  sides_ext (fun _ => Iff.rfl) (fun _ => Iff.rfl)

theorem reflect_zero : reflectGap (lowerBank (0 : Surreal.{u})) = upperBank 0 := by
  apply sides_ext <;> intro t <;> simp [reflectGap,lowerBank,upperBank]

theorem power_zero_bank : close (gapPowerOptions (upperBank (0 : Surreal.{u}))) =
    gapPower (reflectGap (lowerBank 0)) := by
  rw [reflect_zero,power_formula (section_upper_bank _)]

theorem tiny_iff (h : x ≠ 0) : Infinitesimal x ↔ ind x < 0 := by
  rw [← not_le,le_ind_iff h,om_zero]
  change (¬ Dom unitScale.val x) ↔ _
  rw [unit_val]

def inverseInfinity : Sides.{u} :=
  ⟨{x | x ≤ 0 ∨ Infinitesimal x},{x | 0 < x ∧ ¬Infinitesimal x}⟩

theorem power_inverse_infinity : gapPower (upperBank (0 : Surreal.{u})) = inverseInfinity := by
  apply sides_ext
  · intro x
    by_cases p : x = 0
    · exact iff_of_true (.inl p.le) (.inl p.le)
    exact or_congr Iff.rfl (tiny_iff p).symm
  · intro x
    exact and_congr_right fun p => show 0 ≤ ind x ↔ ¬Infinitesimal x by
      rw [tiny_iff (show 0 < x from p).ne',not_lt]

theorem inverse_infinity (h : 0 < x) :
    (x ∈ inverseInfinity.L ↔ 1/x ∈ infinityCut.R) ∧
    (x ∈ inverseInfinity.R ↔ 1/x ∈ infinityCut.L) := by
  have a : x ∈ inverseInfinity.L ↔ 1/x ∈ infinityCut.R := by
    change x ≤ 0 ∨ Infinitesimal x ↔ _
    rw [or_iff_right h.not_le,tiny_iff h.ne',infinite_iff (one_div_pos.mpr h),one_div,
        ind_inv h.ne',neg_pos]
  refine ⟨a,?_⟩
  have k := power_section (section_upper_bank (0 : Surreal.{u}))
  rw [power_inverse_infinity] at k
  exact ⟨fun v => (infinity_gap.2.1 _).resolve_right fun u => (k.1 _ (a.mpr u) _ v).false,
    fun v => (k.2 x).resolve_left fun u => (infinity_gap.1 _ v _ (a.mp u)).false⟩

theorem inverse_ordinary : OrdinaryGap inverseInfinity.{u} := by
  have p := power_section (section_upper_bank (0 : Surreal.{u}))
  rw [power_inverse_infinity] at p
  obtain ⟨a,ha⟩ := infinity_gap.{u}.2.2.2.1
  have b : 0 < a := by simpa using ha 0
  have t : 1/a ∈ inverseInfinity.L := ((inverse_infinity (one_div_pos.mpr b)).1).mpr
    (by rw [one_div_one_div]; exact ha)
  refine ⟨p.1,p.2,⟨1/a,t⟩,⟨1,(inverse_infinity zero_lt_one).2.mpr ⟨1,by simp⟩⟩,?_,?_⟩
  · rintro ⟨x,h,k⟩
    have q := (one_div_pos.mpr b).trans_le (k t)
    have v := (inverse_infinity q).1.mp h
    apply infinity_gap.2.2.2.2.2
    refine ⟨1/x,v,fun y hy => ?_⟩
    have w : 0 < y := by simpa using hy 0
    have z : 1/y ∈ inverseInfinity.L := (inverse_infinity (one_div_pos.mpr w)).1.mpr
      (by rw [one_div_one_div]; exact hy)
    exact le_of_not_gt fun l => ((lt_one_div w q).mp l).not_le (k z)
  · rintro ⟨x,h,k⟩
    have v := (inverse_infinity h.1).2.mp h
    obtain ⟨n,hn⟩ := v
    have w : (0 : Surreal.{u}) < n+1 := by positivity
    have z : 1/((n:Surreal.{u})+1) ∈ inverseInfinity.R :=
      (inverse_infinity (one_div_pos.mpr w)).2.mpr ⟨n+1,by rw [one_div_one_div,Nat.cast_succ]⟩
    exact ((one_div_lt w h.1).mpr (hn.trans_lt (lt_add_one _))).not_le (k z)

end Dissertation.Phase2.Cuesta
