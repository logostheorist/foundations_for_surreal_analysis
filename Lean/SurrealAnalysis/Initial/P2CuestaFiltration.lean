import SurrealAnalysis.Initial.P2CuestaInitialField
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval

/-! Bounded-degree polynomial evaluations contain every prefix
of each of their elements when the base is initial and the parameter
is a simplest outsider. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

open Polynomial

def First (F : Subfield Surreal.{u}) (x : Surreal.{u}) : Prop :=
  ∀ y, Prior y x → y ∈ F

def values (F : Subfield Surreal.{u}) (x : Surreal.{u}) (n : ℕ) : AddSubgroup Surreal.{u} where
  carrier := {y | ∃ p : F[X], p.natDegree ≤ n ∧ p.eval₂ F.subtype x = y}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,h,rfl⟩ ⟨q,k,rfl⟩
    exact ⟨p+q,(natDegree_add_le _ _).trans (max_le h k),eval₂_add _ _⟩
  neg_mem' := by
    rintro _ ⟨p,h,rfl⟩
    exact ⟨-p,by rwa [natDegree_neg],by simp⟩

variable {F : Subfield Surreal.{u}} {m n : ℕ}

theorem constant_value (h : y ∈ F) : y ∈ values F x n :=
  ⟨C (⟨y,h⟩ : F),by simp,eval₂_C _ _⟩

theorem values_mono (h : m ≤ n) : values F x m ≤ values F x n := by
  rintro _ ⟨q,k,rfl⟩
  exact ⟨q,k.trans h,rfl⟩

theorem multiply_values (h : y ∈ values F x m) (k : z ∈ values F x n) :
    y*z ∈ values F x (m+n) := by
  obtain ⟨p,d,rfl⟩ := h
  obtain ⟨q,e,rfl⟩ := k
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add d e),eval₂_mul _ _⟩

theorem variable_good (h : First F x) : Good (values F x 1) x := by
  intro y k
  by_cases e : y = x
  · exact ⟨X,by simp,by rw [eval₂_X,e]⟩
  exact constant_value (h y ⟨k,e⟩)

theorem term_good (init : Initial F) (h : First F x) (a : F) (n : ℕ) :
    Good (values F x n) (a.val * x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact (init _ a.property).mono (fun _ m => constant_value m)
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact good_product (G := values F x (n+1))
      (fun _ m _ k => multiply_values m k) ih (variable_good h)

theorem good_finset_sum {G : AddSubgroup Surreal.{u}} {s : Finset ℕ}
    (f : ℕ → Surreal.{u}) (h : ∀ i ∈ s, Good G (f i)) : Good G (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact good_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact good_sum (G := G) (h _ (Finset.mem_insert_self _ _))
      (ih (fun _ m => h _ (Finset.mem_insert_of_mem m)))

theorem values_initial (init : Initial F) (h : First F x) (n : ℕ) :
    Initial (values F x n) := by
  rintro _ ⟨p,k,rfl⟩
  have q : p.eval₂ F.subtype x = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i).val * x^i := by
    have r := congrArg (eval₂RingHom F.subtype x) p.as_sum_range_C_mul_X_pow
    rw [map_sum] at r
    refine r.trans (Finset.sum_congr rfl ?_)
    intro i _
    change Polynomial.eval₂ F.subtype x (C (p.coeff i) * X^i) = _
    rw [eval₂_mul,eval₂_C,eval₂_X_pow]
    rfl
  rw [q]
  apply good_finset_sum (G := values F x n)
  intro i hi
  exact (term_good init h _ _).mono
    (fun _ m => values_mono ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans k) m)

end Dissertation.Phase2.Cuesta.Ehrlich
