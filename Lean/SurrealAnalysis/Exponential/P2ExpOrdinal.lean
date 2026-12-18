import SurrealAnalysis.Exponential.P2ExpAdmission
import SurrealAnalysis.Passing.Passing

/-! An independent upper bound for the same fallback. On ordinal inputs
there are no Right input options. Every Left output is bounded by a finite
power of the same monomial. If the ordinal ceiling is below the value, it
is itself a separator, contradicting simplicity. No exponential identity
or normal-form formula for g enters this argument. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.GuardComparison Dissertation.ExpOptions
open scoped Dissertation.Phase2.Cuesta
open Syntax

open Dissertation.B060 (length length_ordinal le_length)
open Dissertation.B049 (emb_zero)
open Dissertation.Passing (omega_ordinal)
open Dissertation.ExpDiagram (increasing infinite)
open Cuesta (omega_multiple_lt omega_pos omega_nsmul)
open Ordinal (toSurreal)
local notation "W" => omegaMap
local notation "ι" => toSurreal

private theorem polynomial_bound {t B : Surreal.{u}} (p : 0 ≤ t) (e : t ≤ B)
    (h : ∀ n : ℕ, (n : Surreal.{u}) < B) (n : ℕ) : ∃ k : ℕ, P t n ≤ B ^ k := by
  have b : 0 ≤ B := p.trans e
  have o : 1 ≤ B := by simpa using (h 1).le
  induction n with
  | zero => exact ⟨0,by simp [P]⟩
  | succ n ih =>
    obtain ⟨k,g⟩ := ih
    let m := max (k+1) (n+1)
    refine ⟨m+1,?_⟩
    have l : (↑(n+1 : ℕ)) * P t n ≤ B ^ m := by
      refine le_trans (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)) ?_
      rw [mul_comm]
      apply le_trans (mul_le_mul_of_nonneg_left (h _).le (pow_nonneg b k))
      rw [← pow_succ]
      exact pow_le_pow_right₀ o (le_max_left _ _)
    have r : t^(n+1) ≤ B ^ m :=
      (pow_le_pow_left p e _).trans (pow_le_pow_right₀ o (le_max_right _ _))
    rw [P,pow_succ]
    apply le_trans (add_le_add l r)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by simpa using (h 2).le) (pow_nonneg b m)

private theorem finite_power (a : Surreal.{u}) (k : ℕ) :
    W (W a) ^ k < W (W (a+1)) := by
  rw [← omega_nsmul,nsmul_eq_mul,mul_comm]
  exact increasing (omega_multiple_lt (lt_add_of_pos_right _ zero_lt_one) k)

variable {E : Surreal.{u} → Surreal.{u}}

private theorem bound_left {a b : Ordinal.{u}} (l : b < a)
    (ih : E (ι b) ≤ W (W (ι b + 1))) {z : Surreal.{u}} {n : ℕ}
    (e : z * F n = E (ι b) * P (ι a - ι b) n) :
    z < W (W (ι a + 1)) := by
  have t := sub_nonneg.mpr (toSurreal.monotone l.le)
  have lo : 0 ≤ ι b := by rw [← emb_zero]; exact toSurreal.monotone (Ordinal.zero_le b)
  have v : ι a - ι b ≤ W (W (ι a)) :=
    (sub_le_self _ lo).trans ((ordinal_le_omega a).trans (increasing.monotone (ordinal_le_omega a)))
  obtain ⟨k,r⟩ := polynomial_bound t v (infinite (omega_pos _)) n
  have u : E (ι b) ≤ W (W (ι a)) := by
    rw [← emb_succ] at ih
    exact ih.trans (increasing.monotone (increasing.monotone
      (toSurreal.monotone (Order.succ_le_of_lt l))))
  have q : 1 ≤ F.{u} n := by
    unfold F
    exact_mod_cast Nat.factorial_pos n
  apply (mul_lt_mul_right (F_pos n)).mp
  rw [e]
  refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right (omega_pos _).le q)
  refine lt_of_le_of_lt (mul_le_mul u r ((F_pos _).le.trans (even_or_odd t n)) (omega_pos _).le) ?_
  rw [mul_comm,← pow_succ]
  exact finite_power _ _

theorem ordinal_bound (h : GuardedCut E) (a : Ordinal.{u}) :
    E (ι a) ≤ W (W (ι a + 1)) := by
  induction a using Ordinal.induction with
  | h a ih =>
    let A : Sides.{u} := ⟨Set.range (fun b : Set.Iio a => ι b.val),∅⟩
    have p : Presents A (ι a) := by
      refine ⟨⟨?_,fun _ q => False.elim q⟩,?_⟩
      · rintro _ ⟨b,rfl⟩
        exact toSurreal.strictMono b.property
      intro z t
      rw [length_ordinal]
      exact le_of_not_gt fun bad => (t.1 _ ⟨⟨length z,bad⟩,rfl⟩).not_le (le_length z)
    have c := h _ A p (small_range _) (by dsimp [A]; infer_instance)
    by_contra! bad
    have d := c.2 _ (show Between _ (W (W (ι a + 1))) from by
      refine ⟨?_,fun r hr => bad.trans (c.1.2 r hr)⟩
      rintro z ((rfl|⟨_,⟨b,rfl⟩,n,e⟩)|⟨_,q,_⟩)
      · exact omega_pos _
      · exact bound_left b.property (ih _ b.property) e
      exact False.elim q)
    rw [← emb_succ,omega_ordinal,omega_ordinal,length_ordinal] at d
    rw [← emb_succ,omega_ordinal,omega_ordinal] at bad
    exact bad.not_le ((le_length _).trans (toSurreal.monotone d))

theorem direct_cap (h : GuardedCut E) (x : Surreal.{u}) : E x < cap x :=
  ((strict h) (ceiling x).choose_spec.2.2).trans_le (ordinal_bound h _)

theorem direct_admission (h : GuardedCut E) :
    Generated (liftOne E) ∧ liftOne E = construct stock rule ∧
    Eval.Uniform (rule.eval stock (liftOne E)) (liftOne E) :=
  admission h (direct_cap h)

theorem unique {D : Surreal.{u} → Surreal.{u}} (h : GuardedCut E) (k : GuardedCut D) :
    E = D := by
  have e := (direct_admission h).2.1.trans (direct_admission k).2.1.symm
  exact funext fun x => congrFun e (fun _ => x)

end Dissertation.Phase2.Compounds.Exponential
