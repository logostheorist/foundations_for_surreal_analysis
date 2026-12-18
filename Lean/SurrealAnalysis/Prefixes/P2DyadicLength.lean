import SurrealAnalysis.Prefixes.P2StepLength

/-! Coefficient cost for a positive dyadic multiple of a scale. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
def cost (d : Scale.{u}) (n : ℕ) := length d.val ♯ W d ⨳ n

theorem cost_zero (d : Scale.{u}) : cost d 0 = length d.val := by simp [cost]

theorem cost_succ (d : Scale.{u}) (n : ℕ) : cost d (n+1) = cost d n + W d := by
  have h : W d ∣ cost d n := by
    induction n with
    | zero => rw [cost_zero]; exact scale_divisible d
    | succ n ih =>
      rw [show cost d (n+1) = cost d n ♯ W d by
        unfold cost; rw [Nat.cast_succ,nmul_add_one,nadd_assoc],natural_increment ih]
      exact B045.dvd_add ih (dvd_refl _)
  rw [← natural_increment h]
  unfold cost
  rw [Nat.cast_succ,nmul_add_one,nadd_assoc]

theorem cost_mono (d : Scale.{u}) : Monotone (cost d) :=
  monotone_nat_of_le_succ fun n => by rw [cost_succ]; exact le_add_right _ _

theorem integer_length (d : Scale.{u}) (n : ℕ) :
    length ((n+1:ℕ)*d.val) = cost d n := by
  induction n with
  | zero => simp [cost_zero]
  | succ n ih =>
    rw [cost_succ,← ih]
    exact stepExact (whole _ _) 0 (n+1:ℕ) (by simp)
      (by rw [Nat.cast_succ (n+1),add_mul,one_mul,add_sub_cancel_left,abs_of_pos d.pos,part_zero])

theorem twice (d : Scale.{u}) (n k : ℕ) :
    ((2*k:ℕ):Surreal.{u}) * d.part (n+1) = k*d.part n := by
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm 2,mul_assoc,two_mul,double_part]

theorem odd_step (d : Scale.{u}) (n k : ℕ) :
    length (((2*k+1:ℕ):Surreal.{u}) * d.part (n+1)) =
    max (length (k*d.part n)) (length ((k+1:ℕ)*d.part n)) + W d := by
  rw [Nat.cast_succ,add_mul,one_mul,twice,midpoint]

theorem upper_grid (d : Scale.{u}) (n k a : ℕ) (h : k ≤ (a+1)*2^n) :
    length (k * d.part n) ≤ cost d (a+n) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero,mul_one] at h
    rw [part_zero,Nat.add_zero]
    cases k with
    | zero => simp [length_zero]
    | succ k => rw [integer_length]; exact cost_mono d (by omega)
  | succ n ih =>
    rw [pow_succ,← Nat.mul_assoc] at h
    rcases show ∃ j, k = 2*j ∨ k = 2*j+1 from ⟨k/2,by omega⟩ with ⟨j,rfl|rfl⟩
    · rw [twice]
      exact (ih j (by omega)).trans (cost_mono d (by omega))
    rw [odd_step,Nat.add_succ a n,cost_succ]
    exact add_le_add (max_le (ih j (by omega)) (ih (j+1) (by omega))) le_rfl

theorem lower_grid (d : Scale.{u}) (n k a : ℕ) (h : a*2^n < k)
    (red : n = 0 ∨ k % 2 = 1) : cost d (a+n) ≤ length (k * d.part n) := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero,mul_one] at h
    rw [part_zero,Nat.add_zero]
    cases k with
    | zero => omega
    | succ k => rw [integer_length]; exact cost_mono d (by omega)
  | succ n ih =>
    rw [pow_succ,← Nat.mul_assoc] at h
    obtain ⟨j,rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2,by omega⟩
    rw [odd_step,Nat.add_succ a n,cost_succ]
    apply add_le_add _ le_rfl
    by_cases t : n = 0 ∨ (j+1)%2 = 1
    · exact le_max_of_le_right (ih (j+1) (by omega) t)
    have even : a*2^n % 2 = 0 := by
      cases n with
      | zero => simp at t
      | succ n => rw [pow_succ,← Nat.mul_assoc]; omega
    exact le_max_of_le_left (ih j (by omega) (by omega))

end Dissertation.Phase2.PureLengths
