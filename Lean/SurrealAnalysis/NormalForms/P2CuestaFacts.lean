import SurrealAnalysis.NormalForms.P2CuestaScales
import SurrealAnalysis.Gaps.P2CuestaExamples

/-! §2.3, Fact 1. The restrictions on the coefficients matter. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length length_zero)
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B025 Dissertation.SurdReview Dissertation.CutReview
variable {a b x y : Surreal.{u}}

theorem zero_is_prior (h : x ≠ 0) : Prior 0 x :=
  ⟨⟨by change length (0 : Surreal.{u}) ≤ length x; rw [length_zero]; exact Ordinal.zero_le _,
    fun i hi => by change i < length (0 : Surreal.{u}) at hi
                   rw [length_zero] at hi
                   exact (Ordinal.not_lt_zero _ hi).elim⟩,h.symm⟩

theorem prior_one (p : 0 < x) (h : x ≠ 1) : Prior 1 x :=
  ⟨simplest first_positive ⟨fun t he => (show t = 0 from he).trans_lt p,
    fun _ he => False.elim he⟩,h.symm⟩

theorem half_eq_part (n : ℕ) : (1/2^n : Surreal.{u}) = Surreal.powHalf n := by
  induction n with
  | zero => rw [pow_zero,div_one]; rfl
  | succ n ih =>
    apply mul_left_cancel₀ (show (2 : Surreal.{u}) ≠ 0 by norm_num)
    rw [Surreal.double_powHalf_succ_eq_powHalf,← ih,pow_succ]
    field_simp
    exact mul_comm ..

/-- Item (10) with a canonical right option and every natural n, including zero. -/
theorem omega_right_prior (h : y ∈ (canonical x).R) (n : ℕ) :
    Prior (1/2^n * omegaMap y) (omegaMap x) := by
  obtain ⟨d,rfl⟩ := onto y
  have w : omegaMap x < d.val := (om_strict h.2).trans_eq (scale_value d)
  have p := (om_prior h.1).1
  rw [scale_value] at p
  have k : d.strict.mem (omegaMap x) := by
    obtain ⟨e,rfl⟩ := onto x
    rw [scale_value] at w ⊢
    exact Scale.smaller w
  rw [half_eq_part,scale_value]
  exact ⟨Scale.part_prefix p (omega_pos x) k n,fun he => k (he ▸ d.part_dom n)⟩

/-- Diagnostic for the unrestricted surreal-coefficient reading of item (2).
Take a = 1, b = omega and x = -1. -/
theorem unrestricted_scaling_obstruction :
    Prior (1 : Surreal.{u}) (omegaMap 1) ∧
    ¬ Prior (omegaMap (-1) * 1) (omegaMap (-1) * omegaMap (1 : Surreal.{u})) := by
  have b : (1 : Surreal.{u}) < omegaMap 1 := om_zero.symm.trans_lt (om_strict zero_lt_one)
  refine ⟨prior_one (omega_pos _) b.ne',?_⟩
  rw [mul_one,← omega_add,neg_add_cancel,om_zero]
  have t : omegaMap (-1 : Surreal.{u}) < 1 :=
    (om_strict (neg_lt_zero.mpr zero_lt_one)).trans_eq om_zero
  intro h
  exact not_le_of_lt (prior_shorter h) (by
    rw [one_length]
    exact (show (1 : Ordinal.{u}) ≤ 2 by norm_num).trans (interior_length (omega_pos _) t))

/-- The printed left expression in item (7), with addition between omega(y)
and the coefficient option. -/
def printedDyadicLeft (y r : Surreal.{u}) : Set Surreal.{u} :=
  {z | ∃ l ∈ (canonical r).L, ∃ a ∈ (canonical y).L, ∃ n : ℕ,
    omegaMap y + l + omegaMap a * n = z}

theorem half_dyadic_noninteger :
    dyadic (1/2) ∧ ¬ ∃ k : ℤ, (1/2 : ℝ) = k := by
  refine ⟨⟨1,1,by norm_num⟩,?_⟩
  rintro ⟨k,h⟩
  have p : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by rw [← h]; norm_num)
  have q : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by rw [← h]; norm_num)
  omega

/-- At y = 1, r = 1/2, l = a = 0, n = 1, a Left option is too large.
This failure does not depend on the right side. -/
theorem printed_dyadic_obstruction (R : Set Surreal.{u}) :
    ¬ Between ⟨printedDyadicLeft 1 (1/2),R⟩ (omegaMap 1 * (1/2)) := by
  intro h
  have g : 0 ∈ (canonical (1/2 : Surreal.{u})).L :=
    ⟨zero_is_prior (half_pos zero_lt_one).ne',half_pos zero_lt_one⟩
  have k : 0 ∈ (canonical (1 : Surreal.{u})).L := ⟨zero_is_prior one_ne_zero,zero_lt_one⟩
  have l := h.1 _ ⟨0,g,0,k,1,rfl⟩
  rw [add_zero,om_zero,Nat.cast_one,mul_one] at l
  exact not_le_of_lt l ((mul_lt_of_lt_one_right (omega_pos _) (half_lt_self zero_lt_one)).le.trans
    (le_add_of_nonneg_right zero_le_one))

end Dissertation.Phase2.Cuesta
