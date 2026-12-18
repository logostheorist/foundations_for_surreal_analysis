import SurrealAnalysis.RealAlgebra.P2ConjugateFactors
import SurrealAnalysis.RealAlgebra.P2HilbertFraction
import SurrealAnalysis.RealAlgebra.P2PrimeIntersection

/-! Derive the scalar-square premise and apply it in §2.13.
The remaining geometric premise is Stengle's prime point theorem. -/
noncomputable section
namespace Dissertation.Positiv
open Dissertation.B055 Dissertation.Phase2.Arithmetic.Fractions
open Polynomial
variable {k E : Type*} [LinearOrderedField k] [Field E] [IsAlgClosed E]
  {j : k →+* E} {n : ℕ}

theorem positive_squares (c : Complexification j) : Squares k := by
  intro a h
  let p : k[X] := X^2 - C a
  have ev (x : k) : p.eval x = x^2 - a := by simp [p]
  by_contra no
  have sign := sign_without_roots (c.factors p)
    (fun x eq => no ⟨x,(sub_eq_zero.mp ((ev x).symm.trans eq)).symm⟩) 0 (a+1)
  have neg : p.eval 0 < 0 := by simpa [ev] using h
  have pos : 0 < p.eval (a+1) := by
    rw [ev,show (a+1)^2-a = a^2+(a+1) by ring]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (add_pos h zero_lt_one)
  exact (not_lt_of_ge pos.le) (sign.1.mp neg)

theorem weak_over_closed (c : Complexification j) (points : PrimePoints n (RingHom.id k))
    {F G : Set (Poly n k)} (hf : F.Finite) (H : Finset (Poly n k)) :
    (¬ ∃ x, Locus (RingHom.id k) F G x ∧ ∀ h ∈ H, MvPolynomial.eval₂Hom (RingHom.id k) x h ≠ 0) ↔
    ∃ b ∈ cone F, ∃ u ∈ Ideal.span G, ∃ m : ℕ, 0 < m ∧
      b + u + (∏ h ∈ H, h)^(2*m) = 0 :=
  weak_certificate (positive_squares c) points hf H

theorem zeros_over_closed (c : Complexification j) (points : PrimePoints n (RingHom.id k))
    (I : Ideal (Poly n k)) : I = vanishing (RingHom.id k) (zeros I) ↔ RealIdeal I :=
  real_iff (positive_squares c) points I

theorem hilbert_over_closed (c : Complexification j) (points : PrimePoints n (RingHom.id k))
    {L : Type*} [Field L] [Algebra (Poly n k) L] [IsFractionRing (Poly n k) L] (x : L)
    (h : ∀ p q : Poly n k, Reduced p q →
      algebraMap (Poly n k) L p / algebraMap (Poly n k) L q = x → Nonnegative p q) :
    IsSumSq x :=
  hilbert17 (positive_squares c) points x h

end Dissertation.Positiv
