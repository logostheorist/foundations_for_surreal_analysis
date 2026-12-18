import SurrealAnalysis.Exponential.P2ExpAddition
import SurrealAnalysis.Nested.P2ExpTruncation
import SurrealAnalysis.Exponential.P2ExpSeries
import SurrealAnalysis.Ordinals.P2CuestaOmega

/-! On a positive infinite monomial each finite Taylor sum lies
below the next power. The exponential exceeds every finite power. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview
open Dissertation.GuardComparison Finset Cuesta Signs.Growth
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "W" => omegaMap
variable {x y z a b w : Surreal.{u}}

theorem exp_multiple (x : Surreal.{u}) (n : ℕ) :
    E (x*n) = E x ^ n := by
  induction n with
  | zero => simp [at_zero]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,addition,ih,pow_succ]

theorem scale_growth (p : 0 < a) (e : E (W a) = W b) (n : ℕ) :
    a*n < b := by
  have h := omega_pos a
  have f := in_pos h (n+1)
  have u := step_exp h.ne _ (by rwa [sub_zero] : T (W a) (n+1) ∈ factors (W a - 0))
  rw [at_zero,one_mul,e] at u
  have v := single_le_sum (f := term (W a)) (fun i _ => term_pos h.le i)
    (mem_range.mpr (Nat.lt_succ_self (n+1)))
  rw [← T_sum,term] at v
  have k := (div_lt_iff₀ (F_pos _)).mp (v.trans_lt u)
  have j : (n+1) • a ≤ b := omega_dom.mp
    ⟨(n+1).factorial,by
      rw [abs_of_pos (omega_pos _),abs_of_pos (omega_pos _),omega_nsmul,mul_comm]
      exact k.le⟩
  rw [succ_nsmul,nsmul_eq_mul,mul_comm _ a] at j
  exact (lt_add_of_pos_right _ p).trans_le j

theorem taylor_ceiling (p : 0 < a) (n : ℕ) :
    T (W a) n < W ((n+1) • a) := by
  have u : 1 < W a := om_zero.symm.trans_lt (om_strict p)
  have t : T (W a) n ≤ ∑ _i ∈ range (n+1), (W a)^n := by
    rw [T_sum]
    apply sum_le_sum
    intro i hi
    have h : (1 : Surreal.{u}) ≤ F i := by
      unfold F
      exact_mod_cast Nat.factorial_pos i
    exact (div_le_self (pow_nonneg (omega_pos a).le i) h).trans
      (pow_le_pow_right₀ u.le (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm,← omega_nsmul] at t
  exact t.trans_lt (omega_multiple_lt (by rw [succ_nsmul]; exact lt_add_of_pos_right _ p) _)

theorem index_grows (p : 0 < a) (e : E (W a) = W b) (n : ℕ) :
    W (ind a)*n < b := by
  obtain ⟨k,u⟩ := (ind_spec p.ne').2
  rw [abs_of_pos (omega_pos _),abs_of_pos p] at u
  apply lt_of_le_of_lt _ (scale_growth p e (k*n))
  rw [Nat.cast_mul,← mul_assoc,mul_comm a]
  exact mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)

theorem mapped_multiple (l : x < y) (tx : E (W x) = W a)
    (ty : E (W y) = W b) (n : ℕ) : a*n < b := by
  apply om_strict.lt_iff_lt.mp
  rw [mul_comm a,← nsmul_eq_mul,omega_nsmul,← tx,← ty,← exp_multiple]
  exact exponential.2.1 (omega_multiple_lt l n)

theorem g_growth (p : 0 < a) (n : ℕ) : a*n < W (g a) := by
  have h := (g_uniform p (ind_spec p.ne') (canonical_presents a)).1.1 (ind a) (.inl rfl)
  obtain ⟨k,t⟩ := (ind_spec p.ne').1
  rw [abs_of_pos p,abs_of_pos (omega_pos _)] at t
  apply lt_of_le_of_lt _ (omega_multiple_lt h (k*n))
  rw [Nat.cast_mul,← mul_assoc,mul_comm (W (ind a))]
  exact mul_le_mul_of_nonneg_right t (Nat.cast_nonneg _)

def ScalesBefore (a : Surreal.{u}) := ∀ z, Prior z a → 0 < z → E (W z) = W (W (g z))

theorem candidate_prefix (p : 0 < a) (ih : ScalesBefore a) :
    Extends (W (W (g a))) (E (W a)) := by
  obtain ⟨b,t⟩ := pure_power (pure_omega p)
  rw [t]
  apply omega_prefix
  apply simplest (omega_uniform (g_uniform p (ind_spec p.ne') (canonical_presents a)))
  constructor
  · rintro _ (rfl|⟨x,(rfl|⟨z,l,q,rfl⟩),n,rfl⟩)
    · simpa using scale_growth p t 0
    · exact index_grows p t n
    exact mapped_multiple l.2 (ih z l.1 q) t n
  rintro _ ⟨_,⟨z,l,rfl⟩,n,rfl⟩
  rw [lt_div_iff₀ (by positivity : (0 : Surreal.{u}) < 2^n)]
  simpa using mapped_multiple l.2 t (ih z l.1 (p.trans l.2)) (2^n)

end Dissertation.Phase2.Compounds.Exponential
