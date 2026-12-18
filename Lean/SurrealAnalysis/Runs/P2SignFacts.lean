import SurrealAnalysis.Prefixes.TermLengths
import SurrealAnalysis.Runs.P2SignKey
import SurrealAnalysis.Ordinals.OmegaExamples
import SurrealAnalysis.Majorants.Equality
import Mathlib.SetTheory.Cardinal.Cofinality

/-! Selected birthday facts for the actual support, including the cardinal
bound at infinite input length. Ordinal and natural arithmetic differ. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B045 Dissertation.B045.Scale
open Dissertation.B047 (nu power nu_zero_iff onto)
open Dissertation.B060 (length length_ordinal length_zero length_neg)
open Dissertation.SurdReview
open Dissertation.CutReview (om_zero)
open Ordinal Order Cardinal
open scoped NaturalOps

theorem card_omega_power {K : Cardinal.{u}} (hK : ℵ₀ ≤ K)
    (a : Ordinal.{u}) (ha : a.card ≤ K) : (omega0 ^ a).card ≤ K := by
  induction a using limitRecOn with
  | H₁ => rw [opow_zero,card_one]; exact one_lt_aleph0.le.trans hK
  | H₂ a ih =>
    rw [opow_succ,card_mul,card_omega0]
    exact (Cardinal.mul_le_max _ _).trans
      (max_le (max_le (ih ((card_le_card (le_succ a)).trans ha)) hK) hK)
  | H₃ a l ih =>
    rw [opow_limit omega0_pos.ne' l,Cardinal.card_le_iff]
    apply bsup_lt_ord_of_isRegular (isRegular_succ hK) (lt_succ_iff.mpr ha)
    exact fun i hi => Cardinal.card_le_iff.mp (ih _ hi ((card_le_card hi.le).trans ha))

theorem omega_card (a : Surreal.{u}) (h : omega0 ≤ length a) :
    (length (omegaMap a)).card = (length a).card := by
  have le := card_le_card h
  rw [card_omega0] at le
  exact le_antisymm ((card_le_card (omega_upper a)).trans (card_omega_power le _ le_rfl))
    (card_le_card (omega_lower a))

theorem length_one : length (1 : Surreal.{u}) = 1 := by
  rw [← emb_unit,length_ordinal]

/-- The coefficient claim at exponent zero, if allowed, fails for r = 2. -/
theorem coefficient_zero :
    (length (omegaMap (0 : Surreal.{u}))).card <
      (length (omegaMap (0 : Surreal.{u}) * 2)).card := by
  rw [om_zero,one_mul,length_one,card_one,one_lt_card]
  apply toSurreal.lt_iff_lt.mp
  rw [emb_unit]
  exact (by norm_num : (1 : Surreal.{u}) < 2).trans_le (Dissertation.B060.le_length _)

variable {d e : Scale.{u}} {x y : Surreal.{u}}

theorem scale_term (h : e ∈ active x) :
    length (omegaMap (power e)) ≤ length (term x e) := by
  rw [scale_value]
  have t := e.first _ (abs_pos.mpr (show term x e ≠ 0 from h))
    ((Dom.of_le (abs_abs _).le).trans (size_of_term x e))
    ((term_dom h).trans (Dom.of_le (abs_abs _).ge))
  rcases le_total 0 (term x e) with b|b
  · rwa [abs_of_nonneg b] at t
  rwa [abs_of_nonpos b,length_neg] at t

theorem scale_shorter (h : e ∈ active x) :
    length (omegaMap (power e)) ≤ length x :=
  (scale_term h).trans (term_length _ _)

theorem unit_support : nu (1 : Surreal.{u}) = 1 := by
  refine ((support_shorter _).trans_eq length_one).antisymm (one_le_iff_pos.mpr ?_)
  exact Ordinal.pos_iff_ne_zero.mpr (mt (nu_zero_iff _).mp one_ne_zero)

theorem unit_exponent (h : e ∈ active (1 : Surreal.{u})) : power e = 0 ∧ coeff 1 e = 1 := by
  obtain ⟨d,p⟩ := onto (0 : Surreal.{u})
  have eq : d.val = 1 := by rw [← scale_value,p,om_zero]
  have v := term_coeff d.val d e
  rw [self_term,eq] at v
  have m : 1 = e.val := by
    by_contra n
    rw [if_neg n] at v
    exact e.nonzero_iff.mpr h v
  have s : d = e := ext_val (eq.trans m)
  subst e
  exact ⟨p,eq ▸ coeff_one d⟩

/-- The right-hand side of item (7), with the support in decreasing order. -/
def exponentSup (x : Surreal.{u}) :=
  ⨆ i : Set.Iio (nu x), length (power (Blocks.key x i.val i.property)) * omega0

theorem support_obstruction :
    (exponentSup (1 : Surreal.{u})).card < (nu (1 : Surreal.{u})).card := by
  have h : exponentSup (1 : Surreal.{u}) = 0 := by
    refine le_antisymm (Ordinal.iSup_le ?_) (Ordinal.zero_le _)
    intro i
    rw [(unit_exponent (Blocks.key_spec _ i.property).1).1,length_zero,zero_mul]
  rw [unit_support,h,card_one,card_zero]
  exact zero_lt_one

theorem support_bound (x : Surreal.{u}) (D : Ordinal.{u})
    (h : ∀ e ∈ active x, length (term x e) ≤ D) :
    length x ≤ D ⨳ nu x := (support_length _ _ h).trans_eq (nmul_comm _ _)

theorem pair_terms (lift : CoefficientLift.{u}) (x y : Surreal.{u}) (d e : Scale.{u}) :
    length (term x d * term y e) ≤ length (term x d) ⨳ length (term y e) :=
  lift d e (scale_estimate lift d e) _ _ (pure x d) (size_of_term _ _)
    (pure y e) (size_of_term _ _)

theorem weak_product (lift : CoefficientLift.{u}) (x y : Surreal.{u}) :
    length (x*y) ≤ omega0 ⨳ (length x ⨳ length x) ⨳ (length y ⨳ length y) :=
  weak_length (pair_length lift x y)

end Dissertation.Phase2.Signs.Facts
