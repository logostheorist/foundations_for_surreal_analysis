import SurrealAnalysis.BirthdayFields.P2SignSubfields
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval

/-! Proposition O. All coefficients and roots are compared in one
ordered field K. Monic factors of degree one and strictly positive
monic quadratic factors are prime there. Carrying their primality
explicitly makes the cancellation argument independent of choices
of ordering or multiplicity in a factorization. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Hull
open Polynomial
variable {K : Type u} [LinearOrderedField K] {A B : Subfield K} {f p : K[X]}

def Over (S : Set K) (p : K[X]) := ∀ i ∈ p.support, p.coeff i ∈ S

theorem all_coeff (A : Subfield K) (h : Over (A : Set K) p) (i : ℕ) : p.coeff i ∈ A := by
  by_cases k : p.coeff i = 0
  · exact k.symm ▸ A.zero_mem
  exact h i (mem_support_iff.mpr k)

structure Factor (f : K[X]) : Prop where
  monic : f.Monic
  prime : Prime f
  shape : (∃ x, f = X - C x) ∨ (f.natDegree = 2 ∧ ∀ x, 0 < f.eval x)

inductive SplitsOver (A : Subfield K) : K[X] → Prop where
  | scalar (x : K) (h : x ∈ A) : SplitsOver A (C x)
  | add {p f : K[X]} (s : SplitsOver A p) (hf : Factor f) (c : Over (A : Set K) f) :
      SplitsOver A (p*f)

def RealClosed (A : Subfield K) := ∀ p : K[X], Over (A : Set K) p → SplitsOver A p

theorem SplitsOver.root (s : SplitsOver A p) (nz : p ≠ 0) {x : K} (h : p.eval x = 0) :
    x ∈ A := by
  induction s with
  | scalar c _ => exact False.elim (C_ne_zero.mp nz (by rwa [eval_C] at h))
  | @add p f _ hf c ih =>
    rw [eval_mul,mul_eq_zero] at h
    rcases h with h|h
    · exact ih (left_ne_zero_of_mul nz) h
    rcases hf.shape with ⟨a,rfl⟩|k
    · rw [eval_sub,eval_X,eval_C,sub_eq_zero] at h
      have b := all_coeff A c 0
      rw [coeff_sub,coeff_X,coeff_C] at b
      simpa [h] using b
    exact False.elim ((k.2 x).ne' h)

theorem SplitsOver.no_root (s : SplitsOver A p) (h : ∀ x, p.eval x ≠ 0) :
    Even p.natDegree ∧ ∀ x y, 0 < p.eval x ↔ 0 < p.eval y := by
  induction s with
  | scalar c _ => simp [natDegree_C]
  | @add p f _ hf _ ih =>
    have g (x : K) : p.eval x ≠ 0 :=
      left_ne_zero_of_mul (by rw [← eval_mul]; exact h x)
    have nz : p ≠ 0 := fun e => g 0 (by rw [e,eval_zero])
    rcases hf.shape with ⟨a,rfl⟩|k
    · exact False.elim (h a (by simp))
    rw [natDegree_mul nz hf.prime.ne_zero,k.1]
    refine ⟨(ih g).1.add (by decide),fun x y => ?_⟩
    rw [eval_mul,eval_mul,mul_pos_iff_of_pos_right (k.2 x),
      mul_pos_iff_of_pos_right (k.2 y)]
    exact (ih g).2 _ _

theorem RealClosed.odd_root (rc : RealClosed A) {p : K[X]} (a : Over (A : Set K) p)
    (h : Odd p.natDegree) : ∃ x ∈ A, p.eval x = 0 := by
  have nz : p ≠ 0 := by rintro rfl; simp at h
  have s := rc _ a
  by_contra! k
  have ev := (s.no_root (fun x e => k x (s.root nz e) e)).1
  exact Nat.not_even_iff_odd.mpr h ev

theorem RealClosed.square (rc : RealClosed A) {x : K} (a : x ∈ A) (h : 0 < x) :
    ∃ y ∈ A, y^2 = x := by
  let p := X^2 - C x
  have c : Over (A : Set K) p := by
    intro i _
    unfold p
    rw [coeff_sub,coeff_X_pow,coeff_C]
    apply A.sub_mem <;> split
    · exact A.one_mem
    · exact A.zero_mem
    · exact a
    · exact A.zero_mem
  have u (y : K) : p.eval y = y^2-x := by simp [p]
  have z : p.eval 0 < 0 := by rw [u]; simpa
  have nz : p ≠ 0 := fun e => z.ne (by rw [e,eval_zero])
  by_contra! k
  have s := rc _ c
  have nr (y : K) : p.eval y ≠ 0 :=
    fun e => k y (s.root nz e) (sub_eq_zero.mp ((u y).symm.trans e))
  have r : 0 < p.eval (x+1) := by rw [u]; nlinarith [sq_nonneg x]
  exact z.not_le (((s.no_root nr).2 _ _).mp r).le

theorem SplitsOver.cancel (s : SplitsOver A p) (nz : p ≠ 0) (hf : Factor f) (d : f ∣ p) :
    Over (A : Set K) f ∧ ∃ q, p = q*f ∧ SplitsOver A q := by
  induction s with
  | scalar c _ =>
    exact False.elim (hf.prime.not_unit (isUnit_of_dvd_unit d
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp nz)))))
  | @add p g s k c ih =>
    rcases hf.prime.dvd_or_dvd d with l|r
    · obtain ⟨a,q,e,h⟩ := ih (left_ne_zero_of_mul nz) l
      exact ⟨a,q*g,by rw [e,mul_right_comm],h.add k c⟩
    have e := eq_of_monic_of_associated hf.monic k.monic
      (hf.prime.irreducible.associated_of_dvd k.prime.irreducible r)
    subst g
    exact ⟨c,_,rfl,s⟩

theorem SplitsOver.strip (s : SplitsOver A (p*f)) (nz : p*f ≠ 0) (hf : Factor f) :
    Over (A : Set K) f ∧ SplitsOver A p := by
  obtain ⟨a,q,e,h⟩ := s.cancel nz hf (dvd_mul_left _ _)
  exact ⟨a,(mul_right_cancel₀ hf.prime.ne_zero e).symm ▸ h⟩

end Dissertation.Phase2.Witness.Hull
