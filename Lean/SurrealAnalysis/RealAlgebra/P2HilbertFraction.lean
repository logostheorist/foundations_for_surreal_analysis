import SurrealAnalysis.RealAlgebra.P2GuardedFraction
import SurrealAnalysis.RealAlgebra.P2RealIdeals
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.Basic

/-! Definition 49 and Theorem 37. The certificate proof avoids needing
a choice of ordering on the rational function field. -/
noncomputable section
namespace Dissertation.Phase2.Arithmetic.Fractions
open Dissertation.Positiv MvPolynomial
variable {k L : Type*} [LinearOrderedField k] [Field L] {n : ℕ}

theorem reduced_independent {p q r s : Poly n k}
    (a : Reduced p q) (b : Reduced r s) (e : p*s = r*q) :
    Nonnegative p q ↔ Nonnegative r s := independent a b e

theorem reduced_exists [Algebra (Poly n k) L] [IsFractionRing (Poly n k) L] (x : L) :
    ∃ p q : Poly n k, Reduced p q ∧
      algebraMap (Poly n k) L p / algebraMap (Poly n k) L q = x := by
  exact ⟨_,_,⟨nonZeroDivisors.ne_zero (IsFractionRing.den (Poly n k) x).property,
    IsFractionRing.num_den_reduced _ x⟩,IsFractionRing.mk'_num_den' _ x⟩

theorem compatible {K : Type*} [Field K] (i : Poly n k →+* L) (e : L →+* K) (p : Poly n k) :
    e (i p) = eval₂Hom ((e.comp i).comp C) (fun j => e (i (X j))) p := by
  have h : e.comp i = eval₂Hom ((e.comp i).comp C) (fun j => e (i (X j))) :=
    MvPolynomial.ringHom_ext (fun _ => by rw [eval₂Hom_C]; rfl) (fun _ => by rw [eval₂Hom_X']; rfl)
  exact DFunLike.congr_fun h p

private theorem square (a : L) : IsSumSq (a^2) := by
  simpa [pow_two] using IsSumSq.sq_add a 0 .zero

private theorem quotient {a b : L} (ha : IsSumSq a) (hb : IsSumSq b) : IsSumSq (a/b) := by
  rw [div_eq_mul_inv]
  apply sos_mul ha
  have eq : b⁻¹ = b * (b⁻¹)^2 := by
    by_cases h : b = 0
    · simp [h]
    rw [pow_two,← mul_assoc,mul_inv_cancel₀ h,one_mul]
  rw [eq]
  exact sos_mul hb (square _)

private theorem collapse [NeZero (2 : L)] (h : IsSumSq (-1 : L)) (t : L) :
    IsSumSq t := by
  have e : t = ((t+1)/2)^2 + (-1)*((t-1)/2)^2 := by
    field_simp
    ring
  rw [e]
  exact (square _).add (sos_mul h (square _))

private theorem divide_cert [NeZero (2 : L)] {a b t : L} (ha : IsSumSq a) (hb : IsSumSq b)
    (m : ℕ) (e : b*t = t^(2*m)+a) : IsSumSq t := by
  by_cases z : t = 0
  · rw [z]; exact .zero
  rw [Nat.mul_comm,pow_mul] at e
  by_cases w : b = 0
  · rw [w,zero_mul] at e
    apply collapse
    have k : a = -((t^m)^2) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e.symm)
    have h := quotient ha (square (t^m))
    rwa [k,neg_div,div_self (pow_ne_zero _ (pow_ne_zero _ z))] at h
  have h := quotient ((square (t^m)).add ha) hb
  rwa [← e,mul_comm b,mul_div_cancel_right₀ _ w] at h

private theorem image_sos (i : Poly n k →+* L) (sq : Squares k) {p : Poly n k}
    (h : p ∈ P ∅ ∅) : IsSumSq (i p) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  rw [Ideal.span_empty,Ideal.mem_bot] at hb
  rw [hb,add_zero]
  have u := sos_empty sq ha
  clear ha
  induction u with
  | zero => rw [map_zero]; exact .zero
  | sq_add x s _ ih => rw [map_add,map_mul]; exact .sq_add _ _ ih

theorem hilbert_certificate (sq : Squares k) (points : PrimePoints n (RingHom.id k))
    (i : Poly n k →+* L) {p q : Poly n k}
    (pos : Nonnegative p q) : IsSumSq (i p / i q) := by
  haveI : NeZero (2 : L) := ⟨by
    have e := (i.comp C).injective.ne (two_ne_zero : (2 : k) ≠ 0)
    rwa [map_ofNat,map_zero] at e⟩
  have g : ∀ x, Locus (RingHom.id k) ∅ ∅ x →
      0 ≤ eval₂Hom (RingHom.id k) x (p*q) := by
    intro x _
    rw [map_mul]
    by_cases h : eval₂Hom (RingHom.id k) x q = 0
    · rw [h,mul_zero]
    exact le_of_not_gt (mt (negative_iff h).mpr (not_lt_of_ge (pos x h)))
  obtain ⟨b,hb,a,ha,m,_,e⟩ := (nonneg_iff (fun _ _ h => h) points Set.finite_empty).mp g
  have w := congrArg i e
  simp only [map_mul,map_add,map_pow] at w
  have t := divide_cert (image_sos i sq ha) (image_sos i sq hb) m w
  have eq : i p / i q = i p * i q / (i q)^2 := by
    by_cases h : i q = 0
    · simp [h]
    rw [pow_two,← div_div,mul_div_cancel_right₀ _ h]
  rw [eq]
  exact quotient t (square _)

theorem hilbert17 [Algebra (Poly n k) L] [IsFractionRing (Poly n k) L]
    (sq : Squares k) (points : PrimePoints n (RingHom.id k)) (x : L)
    (h : ∀ p q : Poly n k, Reduced p q →
      algebraMap (Poly n k) L p / algebraMap (Poly n k) L q = x → Nonnegative p q) :
    IsSumSq x := by
  obtain ⟨p,q,r,e⟩ := reduced_exists (n := n) (k := k) x
  exact e ▸ hilbert_certificate sq points (algebraMap (Poly n k) L) (h p q r e)

end Dissertation.Phase2.Arithmetic.Fractions
