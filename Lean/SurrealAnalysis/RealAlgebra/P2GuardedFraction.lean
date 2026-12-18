import SurrealAnalysis.RealAlgebra.RealLocus
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Algebra.Ring.SumsOfSquares

/-! Definition 49 and the guarded transfer step of Theorem 37.
The ordered extension and elementarity remain inputs. The guarded formula is proved to reflect. -/
noncomputable section
namespace Dissertation.Phase2.Arithmetic.Fractions
open Dissertation.Positiv MvPolynomial

variable {k K L : Type*} [LinearOrderedField k] [LinearOrderedField K] [Field L] {n : ℕ}

def Nonnegative (p q : Poly n k) :=
  ∀ x : Fin n → k, eval₂Hom (RingHom.id k) x q ≠ 0 →
    0 ≤ eval₂Hom (RingHom.id k) x p / eval₂Hom (RingHom.id k) x q

def Reduced (p q : Poly n k) := q ≠ 0 ∧ IsRelPrime p q

theorem same_domain {p q r s : Poly n k} [DecompositionMonoid (Poly n k)]
    (a : Reduced p q) (b : Reduced r s) (e : p*s = r*q)
    (v : Poly n k →+* K) : v q = 0 ↔ v s = 0 := by
  have d : q ∣ s := a.2.symm.dvd_of_dvd_mul_left (e.symm ▸ dvd_mul_left q r)
  have f : s ∣ q := b.2.symm.dvd_of_dvd_mul_left (e ▸ dvd_mul_left s p)
  obtain ⟨u,hu⟩ := d
  obtain ⟨w,hw⟩ := f
  constructor
  · intro h; rw [hu,map_mul,h,zero_mul]
  · intro h; rw [hw,map_mul,h,zero_mul]

theorem independent {p q r s : Poly n k} [DecompositionMonoid (Poly n k)]
    (a : Reduced p q) (b : Reduced r s) (e : p*s = r*q) :
    Nonnegative p q ↔ Nonnegative r s := by
  unfold Nonnegative
  apply forall_congr'
  intro x
  let v := eval₂Hom (RingHom.id k) x
  have d : v q ≠ 0 ↔ v s ≠ 0 := not_congr (same_domain a b e v)
  change (v q ≠ 0 → 0 ≤ v p / v q) ↔ (v s ≠ 0 → 0 ≤ v r / v s)
  rw [d]
  apply forall_congr'
  intro hs
  have eq := congrArg v e
  rw [map_mul,map_mul] at eq
  rw [(div_eq_div_iff (d.mpr hs) hs).mpr eq]

theorem negative_iff {a b : K} (h : b ≠ 0) : a / b < 0 ↔ a * b < 0 := by
  have s : a / b * (b*b) < 0 * (b*b) ↔ a / b < 0 := mul_lt_mul_right (mul_self_pos.mpr h)
  rw [zero_mul,← mul_assoc,div_mul_cancel₀ _ h] at s
  exact s.symm

def NegativePoint (j : k →+* K) (p q : Poly n k) :=
  ∃ x : Fin n → K, eval₂Hom j x q ≠ 0 ∧ eval₂Hom j x p * eval₂Hom j x q < 0

theorem no_negative_point (p q : Poly n k) :
    Nonnegative p q ↔ ¬ NegativePoint (RingHom.id k) p q := by
  constructor
  · rintro h ⟨x,nq,lt⟩
    exact ((negative_iff nq).mpr lt).not_le (h x nq)
  intro h x nq
  exact le_of_not_gt fun lt => h ⟨x,nq,(negative_iff nq).mp lt⟩

/-- The transfer premise is uniform in p and q. The tuple witnessing
negativity in the extension must use the same evaluation for both. -/
theorem hilbert_step (p q : Poly n k) (nq : q ≠ 0)
    (i : Poly n k →+* L) (inj : Function.Injective i)
    (j : k →+* K) (x : Fin n → K) (emb : L →+* K)
    (compatible : ∀ r, emb (i r) = eval₂Hom j x r)
    (separate : ¬ IsSumSq (i p / i q) → emb (i p / i q) < 0)
    (reflects : ∀ r s : Poly n k, NegativePoint j r s → NegativePoint (RingHom.id k) r s)
    (pos : Nonnegative p q) : IsSumSq (i p / i q) := by
  by_contra h
  have lt := separate h
  rw [map_div₀,compatible,compatible] at lt
  have nz : eval₂Hom j x q ≠ 0 := by
    rw [← compatible]
    exact fun e => nq (inj ((emb.injective (e.trans (map_zero emb).symm)).trans (map_zero i).symm))
  exact (no_negative_point p q).mp pos (reflects p q ⟨x,nz,(negative_iff nz).mp lt⟩)

open FirstOrder FirstOrder.Language
variable {D : Language} [D.Structure k] [D.Structure K]

structure Symbols (D : Language) where
  add : D.Functions 2
  mul : D.Functions 2
  lt : D.Relations 2

structure Interprets (S : Symbols D) (A : Type*) [LinearOrderedField A] [D.Structure A] : Prop where
  add : ∀ a b : A, Structure.funMap S.add ![a,b] = a + b
  mul : ∀ a b : A, Structure.funMap S.mul ![a,b] = a * b
  lt : ∀ a b : A, Structure.RelMap S.lt ![a,b] ↔ a < b

variable {S : Symbols D}

def Represents (j : k →+* K) (t : D.Term (k ⊕ Fin n)) (p : Poly n k) :=
  ∀ x : Fin n → K, t.realize (Sum.elim j x) = eval₂Hom j x p

theorem polynomial_terms (a : Interprets S k) (b : Interprets S K)
    (j : k →+* K) (p : Poly n k) :
    ∃ t : D.Term (k ⊕ Fin n), Represents (RingHom.id k) t p ∧ Represents j t p := by
  induction p using MvPolynomial.induction_on with
  | h_C c =>
    refine ⟨.var (.inl c),?_,?_⟩ <;> intro x <;> rw [eval₂Hom_C] <;> rfl
  | h_add p q hp hq =>
    obtain ⟨t,u,v⟩ := hp
    obtain ⟨r,w,z⟩ := hq
    refine ⟨S.add.apply₂ t r,?_,?_⟩
    · intro x; rw [Term.realize_functions_apply₂,a.add,u x,w x,map_add]
    · intro x; rw [Term.realize_functions_apply₂,b.add,v x,z x,map_add]
  | h_X p i hp =>
    obtain ⟨t,u,v⟩ := hp
    refine ⟨S.mul.apply₂ t (.var (.inr i)),?_,?_⟩
    · intro x; rw [Term.realize_functions_apply₂,a.mul,u x,map_mul,eval₂Hom_X']; rfl
    · intro x; rw [Term.realize_functions_apply₂,b.mul,v x,map_mul,eval₂Hom_X']; rfl

def guard (S : Symbols D) (t r : D.Term (k ⊕ Fin n)) : D.Formula k :=
  let z : D.Term (k ⊕ Fin n) := .var (.inl 0)
  ((r.equal z).not ⊓ S.lt.formula₂ (S.mul.apply₂ t r) z).iExs id

omit [D.Structure k] in
theorem guard_realize (b : Interprets S K) (j : k →+* K) {p q : Poly n k}
    {t r : D.Term (k ⊕ Fin n)} (u : Represents j t p) (w : Represents j r q) :
    (guard S t r).Realize j ↔ NegativePoint j p q := by
  unfold guard NegativePoint
  rw [Formula.realize_iExs]
  apply exists_congr
  intro x
  simp only [id_eq,Formula.realize_inf,Formula.realize_not,Formula.realize_equal,
    Formula.realize_rel₂,Term.realize_functions_apply₂,Term.realize_var,Sum.elim_inl,
    map_zero,b.lt,b.mul]
  rw [u x,w x]

theorem reflect_guard (a : Interprets S k) (b : Interprets S K)
    (j : k →+* K) (e : k ↪ₑ[D] K) (h : ∀ c, e c = j c) (p q : Poly n k) :
    NegativePoint j p q ↔ NegativePoint (RingHom.id k) p q := by
  obtain ⟨t,u,v⟩ := polynomial_terms a b j p
  obtain ⟨r,w,z⟩ := polynomial_terms a b j q
  rw [← guard_realize b j v z,← guard_realize a (RingHom.id k) u w]
  have hj : e ∘ (RingHom.id k) = (j : k → K) := funext h
  exact hj ▸ e.map_formula (guard S t r) (RingHom.id k)

/-- Use the same ordered-ring symbols and the same coefficients on each side.
The separating extension supplies the indeterminates and their evaluation. -/
theorem hilbert_of_elementary (p q : Poly n k) (nq : q ≠ 0)
    (i : Poly n k →+* L) (inj : Function.Injective i)
    (j : k →+* K) (x : Fin n → K) (emb : L →+* K)
    (compatible : ∀ r, emb (i r) = eval₂Hom j x r)
    (separate : ¬ IsSumSq (i p / i q) → emb (i p / i q) < 0)
    (a : Interprets S k) (b : Interprets S K) (e : k ↪ₑ[D] K)
    (h : ∀ c, e c = j c) (pos : Nonnegative p q) : IsSumSq (i p / i q) :=
  hilbert_step p q nq i inj j x emb compatible separate
    (fun r s => (reflect_guard a b j e h r s).mp) pos

end Dissertation.Phase2.Arithmetic.Fractions
