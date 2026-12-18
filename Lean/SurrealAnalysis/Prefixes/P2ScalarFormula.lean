import SurrealAnalysis.Prefixes.P2ScalarLimit

/-! Fact 4(16). The first identity uses ordinary ordinal sums and
products. For dyadics it also holds with natural operations. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open Signs Cuesta _root_.Order

theorem nondyadic_exact (d : Scale.{u}) {r : ℝ} (p : 0 < r) (h : ¬dyadic r) :
    length (d.val * real r) = length d.val + W d * omega0 := by
  rw [← pure_eq]
  apply infinite_cost
  · exact ⟨by rw [← pure_term d r]; exact Scale.pure _ _,pure_dom _ _⟩
  · rw [pure_eq]
    exact mul_pos d.pos (real_pos p)
  rwa [NormalForm.pure_coeff,if_pos rfl]

theorem finite_product (d : Scale.{u}) (n : ℕ) :
    W d ⨳ n = W d * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,nmul_add_one,ih,natural_increment (dvd_mul_right _ _),mul_add,mul_one]

theorem scalar_length (x : Surreal.{u}) {r : ℝ} (p : 0 < r) :
    length (omegaMap x * real r) =
    length (omegaMap x) + omega0 ^ plusCount x * length (flat (real.{u} r) (real_pos p)) := by
  obtain ⟨d,rfl⟩ := onto x
  rw [scale_value,← weight_power]
  by_cases h : dyadic r
  · obtain ⟨m,l,t⟩ := dyadic_cost.{u} p h
    rw [t,l,cost_ord]
  rw [nondyadic_exact d p h,flat,length_dropFirst,(Signs.Facts.real_nondyadic r).mpr h,
    Ordinal.sub_eq_of_add_eq one_add_omega0]

theorem scalar_dyadic (x : Surreal.{u}) {r : ℝ} (p : 0 < r) (h : dyadic r) :
    length (omegaMap x * real r) =
    length (omegaMap x) ♯ omega0 ^ plusCount x ⨳ length (flat (real.{u} r) (real_pos p)) := by
  obtain ⟨d,rfl⟩ := onto x
  rw [scale_value]
  exact dyadic_natural _ p h

theorem scalar_limit (x : Surreal.{u}) {r : ℝ} (p : 0 < r) (h : ¬dyadic r) :
    length (omegaMap x * real r) =
    length (omegaMap x) + omega0 ^ plusCount x * omega0 := by
  obtain ⟨d,rfl⟩ := onto x
  rw [scale_value,nondyadic_exact d p h,weight_power]

end Dissertation.Phase2.PureLengths
