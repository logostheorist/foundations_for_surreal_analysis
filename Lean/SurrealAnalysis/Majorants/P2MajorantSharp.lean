import SurrealAnalysis.Majorants.P2FirstOmitted
import SurrealAnalysis.Pairs.P2Measures
import SurrealAnalysis.Majorants.P2SignInitial

/-! §4.1. Sharpness at the displayed powers and both signs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Majorants
open Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Scale (coeff)
open Ordinal _root_.Order
open scoped Classical NaturalOps
local notation "ι" => Ordinal.toSurreal

theorem power_head (δ : Ordinal.{u}) :
    head (ι (omega0 ^ (δ+1)) - ι (omega0 ^ δ)) = omega0 ^ (δ+1) := by
  refine le_antisymm ((head_le _).trans (least (sub_le_self _ (nonneg _)))) ?_
  obtain ⟨e,h⟩ := onto (ι δ)
  obtain ⟨f,g⟩ := onto (ι (δ+1))
  have l : e.val < f.val := power_lt.mp (by rw [h,g];exact toSurreal.strictMono (lt_succ _))
  apply le_head
  refine ⟨e.weak,?_⟩
  apply Scale.coeff_injective
  funext d
  rw [← Passing.omega_ordinal,← Passing.omega_ordinal,← h,← g,scale_value,scale_value,
    Scale.weak_coeff,coeff_sub,single,single]
  split
  next a => rw [if_neg (fun p => a.ne (congrArg Scale.val p)),_root_.sub_zero]
  next a => rw [if_neg (show f ≠ d from fun p => a (p ▸ l))]

theorem sharp_example (D : Ordinal.{u}) :
    ∃ δ : Ordinal.{u}, D < omega0 ^ δ ∧
      let a := ι (omega0 ^ (δ+1)) - ι (omega0 ^ δ)
      let b := ι (omega0 ^ δ)
      0 < a ∧ 0 < b ∧ a+b = ι (omega0 ^ (δ+1)) ∧
      head a ♯ head b = omega0 ^ (δ+1) ♯ omega0 ^ δ ∧
      alpha (a+b) ♯ D < head a ♯ head b := by
  let δ := succ (log omega0 D)
  have l : D < omega0 ^ δ :=
    lt_opow_of_log_lt one_lt_omega0 (lt_succ _)
  have g : omega0 ^ δ < omega0 ^ (δ+1) := (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_succ _)
  refine ⟨δ,l,sub_pos.mpr (toSurreal.strictMono g),Passing.ppos _,sub_add_cancel _ _,?_⟩
  dsimp only
  rw [power_head,head_ord,sub_add_cancel,fixed]
  exact ⟨rfl,nadd_lt_nadd_left l _⟩

theorem signed_cancel (a : Ordinal.{u}) :
    ι a + -ι a = 0 ∧ head (ι a) ♯ head (-ι a) = a := by
  have k := (alpha_zero_iff (-ι a)).mpr (neg_nonpos.mpr (nonneg _))
  have u : head (-ι a) = 0 := le_antisymm ((head_le _).trans_eq k) (Ordinal.zero_le _)
  rw [add_neg_cancel,u,head_ord,nadd_zero]
  exact ⟨rfl,rfl⟩

theorem least_absolute :
    Measures.PseudoAbsolute (Measures.measured A.{u}) ∧
    (∀ x : Surreal.{u}, |x| ≤ ι (A x)) ∧
    ∀ f : Surreal.{u} → Ordinal.{u}, (∀ x, |x| ≤ ι (f x)) → A ≤ f :=
  ⟨(Measures.conditions _).mpr pav,fun _ => major _,minimal⟩

theorem real_sum (a b : ℝ) :
    alpha (real.{u} (a+b)) ≤ alpha (real a) ♯ alpha (real b) := by
  rw [map_add];exact alpha_add _ _

theorem idempotent (x : Surreal.{u}) : alpha (ι (alpha x)) = alpha x := fixed _

theorem successor (x : Surreal.{u}) : alpha (x+1) ≤ alpha x + 1 := by
  have h := alpha_add x (ι 1)
  rwa [fixed,emb_unit,nadd_one,← Ordinal.add_one_eq_succ] at h

theorem gamma_zero (a b : Surreal.{u}) (h : alpha a ♯ alpha b = 0) :
    alpha (a+b) = alpha a ♯ alpha b :=
  le_antisymm (alpha_add _ _) (h.trans_le (Ordinal.zero_le _))


theorem one_pair (x : Surreal.{u}) (h : phi x = 1) (b : Signs.beta x 0 = 0) :
    ι (alpha x) = x := by
  have e := Signs.length_sum x
  rw [h,← succ_zero,Signs.sum_succ,Signs.sum_zero,zero_add,Signs.width,b,add_zero,
    ← Signs.initial_alpha] at e
  apply Eq.symm
  apply (major x).eq_of_not_lt
  intro l
  have t := first_minus x l
  rw [← e,Address.stop] at t
  contradiction

end Dissertation.Phase2.Majorants
