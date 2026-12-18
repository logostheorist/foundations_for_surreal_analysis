import SurrealAnalysis.Ranks.CompositionBounds
import Mathlib.SetTheory.Ordinal.Principal

/-!
# The additive maximum inequality survives

This proof avoids the manuscript's unsupported pointwise growth estimate.
It uses numeric birthday representatives, natural ordinal addition for
birthdays of sums, and closure below epsilon cutoffs.
-/

noncomputable section

universe u

namespace Dissertation.B060

open Ordinal SetTheory
open scoped NaturalOps

theorem nadd_le_succ_mul_succ (a b : Ordinal.{u}) : a ♯ b ≤ (a + 1) * (b + 1) := by
  induction a using Ordinal.induction generalizing b with
  | h a iha =>
    induction b using Ordinal.induction with
    | h b ihb =>
      apply Ordinal.nadd_le_iff.mpr
      constructor
      · intro a' ha'
        apply (iha a' ha' b).trans_lt
        calc
          (a' + 1) * (b + 1) = (a' + 1) * b + (a' + 1) := Ordinal.mul_succ _ _
          _ ≤ (a + 1) * b + (a' + 1) := add_le_add_right
            (mul_le_mul_right' (Order.succ_lt_succ ha').le b) _
          _ < (a + 1) * b + (a + 1) := add_lt_add_left (Order.succ_lt_succ ha') _
          _ = (a + 1) * (b + 1) := (Ordinal.mul_succ _ _).symm
      · intro b' hb'
        exact (ihb b' hb').trans_lt
          (Ordinal.mul_lt_mul_of_pos_left (Order.succ_lt_succ hb') (Ordinal.succ_pos a))

theorem nadd_lt_omega_fixed {a b T : Ordinal.{u}}
    (hT : omega0 ^ T = T) (ha : a < T) (hb : b < T) : a ♯ b < T := by
  have hpos : 0 < T := by rw [← hT]; exact opow_pos _ omega0_pos
  have hlim : IsLimit T := by
    rw [← hT]
    exact isLimit_opow_left isLimit_omega0 (ne_of_gt hpos)
  have hmul : Principal (· * ·) T := by
    simpa only [hT] using principal_mul_omega0_opow_opow T
  exact (nadd_le_succ_mul_succ a b).trans_lt (hmul (hlim.succ_lt ha) (hlim.succ_lt hb))

theorem length_add_le (x y : Surreal.{u}) : length (x + y) ≤ length x ♯ length y := by
  obtain ⟨a, ha, hba⟩ := length_eq_numericBirthday x
  obtain ⟨b, hb, hbb⟩ := length_eq_numericBirthday y
  refine csInf_le' ⟨⟨a.val + b.val, a.property.add b.property⟩, ?_, ?_⟩
  · change Surreal.mk (a.val + b.val) (a.property.add b.property) = x + y
    rw [Surreal.mk_add]
    exact congrArg₂ (· + ·) ha hb
  · rw [PGame.birthday_add, hba, hbb]

theorem length_neg_le (x : Surreal.{u}) : length (-x) ≤ length x := by
  obtain ⟨a, ha, hba⟩ := length_eq_numericBirthday x
  refine csInf_le' ⟨⟨-a.val, a.property.neg⟩, ?_, ?_⟩
  · exact congrArg (fun z : Surreal.{u} => -z) ha
  · rw [PGame.birthday_neg, hba]

theorem length_neg (x : Surreal.{u}) : length (-x) = length x := by
  apply le_antisymm (length_neg_le x)
  simpa only [neg_neg] using length_neg_le (-x)

theorem rho_neg (x : Surreal.{u}) : rho (-x) = rho x := by
  simp only [rho, length_neg]

theorem bound_add_max {f g : Surreal.{u} → Surreal.{u}} {a b : Ordinal.{u}}
    (hf : Bound f a) (hg : Bound g b) : Bound (f + g) (max a b) := by
  let M := max a b
  have hfM : Bound f M := bound_mono hf (le_max_left a b)
  have hgM : Bound g M := bound_mono hg (le_max_right a b)
  intro gamma x hx
  let T := phi (M + 1) gamma
  have hi : (0 : Ordinal.{u}) < M + 1 := Ordinal.succ_pos M
  have homega : omega0 ^ T = T := by
    simpa only [phi_zero] using phi_fixed hi gamma
  have hfx : length (f x) < T := length_lt_of_rho_lt homega (hfM gamma x hx)
  have hgx : length (g x) < T := length_lt_of_rho_lt homega (hgM gamma x hx)
  exact (rho_le_length (f x + g x)).trans_lt
    ((length_add_le (f x) (g x)).trans_lt (nadd_lt_omega_fixed homega hfx hgx))

theorem vr_add_le_max (f g : Surreal.{u} → Surreal.{u}) :
    VR (f + g) ≤ max (VR f) (VR g) := by
  cases hf : VR f with
  | top => simp [hf]
  | coe a =>
    cases hg : VR g with
    | top => simp [hg]
    | coe b =>
      have hfa : Bound f a := bound_of_vr_le (by rw [hf])
      have hgb : Bound g b := bound_of_vr_le (by rw [hg])
      have h := vr_le_of_bound (bound_add_max hfa hgb)
      simpa only [WithTop.coe_max, hf, hg] using h

theorem vr_neg (f : Surreal.{u} → Surreal.{u}) : VR (-f) = VR f := by
  apply iSup_congr
  intro gamma
  apply congrArg rankOfBounds
  funext a
  apply propext
  simp only [PartialBound, Pi.neg_apply, rho_neg]

theorem vr_zero : VR (0 : Surreal.{u} → Surreal.{u}) = 0 := by
  have h : Bound (0 : Surreal.{u} → Surreal.{u}) 0 := by
    intro gamma
    apply (partial_zero_iff _ _).mpr
    intro x _hx
    simpa only [Pi.zero_apply, rho_zero] using phi_pos zero_lt_one gamma
  exact le_antisymm (vr_le_of_bound h) bot_le

theorem vr_sub_symm (f g : Surreal.{u} → Surreal.{u}) : VR (f - g) = VR (g - f) := by
  simpa only [neg_sub] using (vr_neg (f - g)).symm

/-- The strong triangle inequality for the ordinal-valued rank distance. -/
theorem vr_distance_triangle (f g h : Surreal.{u} → Surreal.{u}) :
    VR (f - h) ≤ max (VR (f - g)) (VR (g - h)) := by
  simpa only [sub_add_sub_cancel] using vr_add_le_max (f - g) (g - h)

theorem vr_id : VR (id : Surreal.{u} → Surreal.{u}) = 0 := by
  have h : Bound (id : Surreal.{u} → Surreal.{u}) 0 := by
    intro gamma x hx
    simpa only [id_eq, zero_add] using (rho_le_length x).trans_lt hx
  exact le_antisymm (vr_le_of_bound h) bot_le

theorem id_ne_zero : (id : Surreal.{u} → Surreal.{u}) ≠ 0 := by
  intro h
  have hbad : (1 : Ordinal.{u}) = 0 := by
    simpa only [id_eq, Pi.zero_apply, length_ordinal, length_zero] using
      congrArg length (congrFun h (Ordinal.toSurreal (1 : Ordinal.{u})))
  norm_num at hbad

/-- Rank is degenerate as a distance even before considering composition:
identity and zero are distinct functions at rank distance zero. -/
theorem rank_distance_degenerate :
    VR ((id : Surreal.{u} → Surreal.{u}) - 0) = 0 ∧ (id : Surreal.{u} → Surreal.{u}) ≠ 0 :=
  ⟨by simpa only [_root_.sub_zero] using vr_id.{u}, id_ne_zero⟩

end Dissertation.B060
