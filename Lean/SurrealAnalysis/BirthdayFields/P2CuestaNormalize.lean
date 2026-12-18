import SurrealAnalysis.BirthdayFields.P2CuestaTail

/-! Normalize a polynomial by evaluation on its first truncation. On the
tail its successive evaluations have the successive normalized leading
scales. Every coefficient of the normalized polynomial is finite. -/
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

open Polynomial
open Dissertation.Phase2.Witness.Hull (Over RootClosed all_coeff)
variable {p q : Polynomial Surreal.{u}} {i j : ℕ} {a b : Surreal.{u}}

theorem TopIndex.before (h : TopIndex (taylor x q) (power d) 1) (m : d ∈ active x) :
    q.eval (d.weak.trunc x) ≠ 0 ∧
    ind (q.eval (d.weak.trunc x)) = Weight (taylor x q) (power d) 1 := by
  obtain ⟨n,k⟩ := before_error m
  rw [← k] at h
  have eq := h.eval n
  rw [taylor_eval_sub,k] at eq
  exact eq

theorem TopIndex.normalized (h : TopIndex (taylor x q) (power e) 1) (m : e ∈ active x)
    (k : TopIndex (taylor x q) (power d) 1) (l : d ∈ active x) :
    normalizedScale d e ∈ active (q.eval (d.weak.trunc x) / q.eval (e.weak.trunc x)) := by
  obtain ⟨a,b⟩ := h.before m
  obtain ⟨c,r⟩ := k.before l
  apply index_active (div_ne_zero c a)
  rw [div_eq_mul_inv,ind_mul c (inv_ne_zero a),ind_inv a,b,r,normalized_power]
  simp only [Weight,one_smul]
  abel

theorem TopIndex.shift_bound (h : TopIndex (taylor x q) (power e) 1) (m : e ∈ active x)
    (b : i ∈ (taylor (e.weak.trunc x) q).support) :
    Weight (taylor (e.weak.trunc x) q) (power e) i ≤ Weight (taylor x q) (power e) 1 := by
  obtain ⟨n,k⟩ := before_error m
  replace b := mem_support_iff.1 b
  rw [taylor_coeff] at b
  unfold Weight
  rw [taylor_coeff _ _ i,← taylor_eval_sub x]
  rw [← taylor_eval_sub x] at b
  apply le_sub_iff_add_le.mp
  refine weight_bound n ?_ b
  intro j l
  rw [k]
  apply le_sub_iff_add_le.mpr
  rw [shift_weight l]
  by_cases v : j + i = 1
  · rw [v]
    rfl
  exact (h.wins _ (shift_live.1 l) v).le

def normCoeff (q : Polynomial Surreal.{u}) (x : Surreal.{u}) (e : Scale.{u}) (i : ℕ) :=
  (taylor (e.weak.trunc x) q).coeff i * e.val^i / q.eval (e.weak.trunc x)

theorem TopIndex.finite (h : TopIndex (taylor x q) (power e) 1) (m : e ∈ active x)
    (b : i ∈ (taylor (e.weak.trunc x) q).support) :
    ind (normCoeff q x e i) ≤ 0 := by
  obtain ⟨n,k⟩ := h.before m
  rw [normCoeff,div_eq_mul_inv,ind_mul (mul_ne_zero (mem_support_iff.1 b)
    (pow_ne_zero _ e.pos.ne')) (inv_ne_zero n),ind_inv n,k,weight_value e.pos.ne' b,
    show ind e.val = power e from (congrArg ind (scale_value e).symm).trans (ind_omega _)]
  exact _root_.sub_nonpos.2 (h.shift_bound m b)

theorem norm_eval (q : Polynomial Surreal.{u}) (x y : Surreal.{u}) (e : Scale.{u}) :
    q.eval y / q.eval (e.weak.trunc x) =
    ∑ i ∈ (taylor (e.weak.trunc x) q).support,
       normCoeff q x e i * ((y-e.weak.trunc x)/e.val)^i := by
  conv_lhs => rw [← taylor_eval_sub (e.weak.trunc x),eval_eq_sum]
  unfold Polynomial.sum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [normCoeff,div_pow]
  have v := pow_ne_zero i e.pos.ne'
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ v]

end Dissertation.Phase2.Cuesta.Ehrlich
