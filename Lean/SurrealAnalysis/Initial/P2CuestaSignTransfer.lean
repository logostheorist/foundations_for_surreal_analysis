import SurrealAnalysis.Initial.P2CuestaPowerOptions

/-! A polynomial sign discrepancy makes the simplest outsider algebraic.
All input comparisons are in the two given ordered fields. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
universe v
open Polynomial
variable {F : Subfield Surreal.{u}} {K : Type v} [LinearOrderedField K] {i : F →+* K} {a : K}

def AgreeThrough (i : F →+* K) (x : Surreal.{u}) (a : K) (n : ℕ) :=
  ∀ p : F[X], p.natDegree ≤ n → (0 < p.eval₂ F.subtype x ↔ 0 < p.eval₂ i a)

theorem AgreeThrough.lt {n : ℕ} (e : AgreeThrough i x a n)
    {p q : F[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    p.eval₂ F.subtype x < q.eval₂ F.subtype x ↔ p.eval₂ i a < q.eval₂ i a := by
  simpa only [eval₂_sub,sub_pos] using e (q-p) ((natDegree_sub_le _ _).trans (max_le hq hp))

theorem compare_power (f : Initial F) (s : First F x) (m : MatchesCut i x a)
    {n : ℕ} (e : AgreeThrough i x a n) (ind : x^(n+1) ∉ values F x n)
    {q : F[X]} (hq : q.natDegree ≤ n) :
    (q.eval₂ F.subtype x < x^(n+1) ∧ q.eval₂ i a < a^(n+1)) ∨
    (x^(n+1) < q.eval₂ F.subtype x ∧ a^(n+1) < q.eval₂ i a) := by
  obtain ⟨A,h,l,r⟩ := power_options s m n
  have t := values_initial f s n _ (show q.eval₂ F.subtype x ∈ values F x n from ⟨q,hq,rfl⟩)
  have bad : ¬ Between A (q.eval₂ F.subtype x) := fun b => ind (t _ (simplest h b))
  unfold Between at bad
  rw [not_and_or] at bad
  push_neg at bad
  rcases bad with ⟨b,k,d⟩|⟨b,k,d⟩
  · obtain ⟨p,hp,rfl,g⟩ := l b k
    exact Or.inl ⟨d.trans_lt (h.1.1 _ k),
      (le_of_not_gt (mt (e.lt (Nat.le_of_lt_succ hp) hq).2 (not_lt_of_ge d))).trans_lt g⟩
  · obtain ⟨p,hp,rfl,g⟩ := r b k
    exact Or.inr ⟨(h.1.2 _ k).trans_le d,
      lt_of_lt_of_le g (le_of_not_gt (mt (e.lt hq (Nat.le_of_lt_succ hp)).2 (not_lt_of_ge d)))⟩

def rest (p : F[X]) := -(C p.leadingCoeff⁻¹ * p.eraseLead)

theorem rest_degree (p : F[X]) : (rest p).natDegree ≤ p.natDegree - 1 := by
  rw [rest,natDegree_neg]
  exact (natDegree_C_mul_le _ _).trans (eraseLead_natDegree_le _)

theorem monic_expansion (p : F[X]) (h : p ≠ 0) :
    p = C p.leadingCoeff * (X^p.natDegree - rest p) := by
  rw [rest,sub_neg_eq_add,mul_add,← mul_assoc (C p.leadingCoeff) (C _),← map_mul,
    mul_inv_cancel₀ (leadingCoeff_ne_zero.2 h),map_one,one_mul,add_comm]
  exact p.eraseLead_add_C_mul_X_pow.symm

theorem evaluated (i : F →+* K) (a : K) (p : F[X]) (h : p ≠ 0) :
    p.eval₂ i a = i p.leadingCoeff * (a^p.natDegree - (rest p).eval₂ i a) := by
  have e := congrArg (Polynomial.eval₂ i a) (monic_expansion p h)
  rwa [eval₂_mul,eval₂_C,eval₂_sub,eval₂_X_pow] at e

theorem agree_step (f : Initial F) (s : First F x) (m : MatchesCut i x a) (mono : StrictMono i)
    {n : ℕ} (e : AgreeThrough i x a n) (ind : x^(n+1) ∉ values F x n) :
    AgreeThrough i x a (n+1) := by
  intro p hp
  rcases hp.eq_or_lt with h|h
  · have nz : p ≠ 0 := by rintro rfl; simp at h
    have l : (rest p).natDegree ≤ n := by simpa [h] using rest_degree p
    rw [evaluated F.subtype x p nz,evaluated i a p nz,h]
    rcases compare_power f s m e ind l with ⟨u,v⟩|⟨u,v⟩
    · rw [mul_pos_iff_of_pos_right (sub_pos.2 u),mul_pos_iff_of_pos_right (sub_pos.2 v),
        ← map_zero i,mono.lt_iff_lt]
      rfl
    · rw [← neg_mul_neg (F.subtype p.leadingCoeff),← neg_mul_neg (i p.leadingCoeff),
        mul_pos_iff_of_pos_right (neg_pos.2 (sub_neg.2 u)),
        mul_pos_iff_of_pos_right (neg_pos.2 (sub_neg.2 v)),neg_pos,neg_pos,
        ← map_zero i,mono.lt_iff_lt]
      rfl
  · exact e p (Nat.le_of_lt_succ h)

theorem agree_through (f : Initial F) (s : First F x) (m : MatchesCut i x a) (mono : StrictMono i)
    (n : ℕ) (ind : ∀ k < n, x^(k+1) ∉ values F x k) :
    AgreeThrough i x a n := by
  induction n with
  | zero =>
    intro p hp
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp),eval₂_C,eval₂_C,← map_zero i,
      mono.lt_iff_lt]
    rfl
  | succ n ih =>
    exact agree_step f s m mono (ih (fun k h => ind k (Nat.lt_succ_of_lt h))) (ind n (Nat.lt_succ_self _))

end Dissertation.Phase2.Cuesta.Ehrlich
