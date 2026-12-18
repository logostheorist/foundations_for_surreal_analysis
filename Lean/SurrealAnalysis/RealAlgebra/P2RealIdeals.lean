import SurrealAnalysis.RealAlgebra.RealLocus
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! §2.13. Real vanishing ideals, the real Nullstellensatz and the
weak certificate. PrimePoints is the external point theorem of Stengle. -/
noncomputable section
namespace Dissertation.Positiv
open MvPolynomial
variable {n : ℕ} {k K : Type*} [LinearOrderedField k] [LinearOrderedField K]

def vanishing (j : k →+* K) (X : Set (Fin n → K)) : Ideal (Poly n k) where
  carrier := {p | ∀ x ∈ X, eval₂Hom j x p = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro a b ha hb x hx
    rw [map_add,ha x hx,hb x hx,add_zero]
  smul_mem' := by
    intro a b hb x hx
    rw [smul_eq_mul,map_mul,hb x hx,mul_zero]

def RealIdeal (I : Ideal (Poly n k)) :=
  ∀ (m : ℕ) (f : Fin m → Poly n k) (w : Fin m → k), (∀ i, w i ≠ 0) →
    (∑ i, (f i)^2 * C ((w i)^2)) ∈ I → ∀ i, f i ∈ I

theorem vanishing_real (j : k →+* K) (X : Set (Fin n → K)) :
    RealIdeal (vanishing j X) := by
  intro m f w hw h i x hx
  have z := h x hx
  simp only [map_sum,map_mul,map_pow,eval₂Hom_C] at z
  have t := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (sq_nonneg (eval₂Hom j x (f a))) (sq_nonneg (j (w a))))).mp
      z i (Finset.mem_univ i)
  by_contra ne
  exact pow_ne_zero 2 ne (Or.resolve_right (mul_eq_zero.mp t)
    (pow_ne_zero _ ((map_ne_zero_iff j j.injective).mpr (hw i))))

theorem extend_points (j : k →+* K) (X : Set (Fin n → k)) :
    RealIdeal (vanishing (RingHom.id K) ((fun x => j ∘ x) '' X)) :=
  vanishing_real _ _

def Squares (k : Type*) [LinearOrderedField k] := ∀ a : k, 0 < a → ∃ b, a = b^2

def cone (F : Set (Poly n k)) := Subsemiring.closure {p | p ∈ F ∨ ∃ t, p = t^2}

theorem scalar_free (sq : Squares k) (F : Set (Poly n k)) : S F = cone F := by
  unfold S cone
  apply le_antisymm
  · apply Subsemiring.closure_le.mpr
    rintro p (h|⟨a,ha,rfl⟩|⟨u,rfl⟩) <;> apply Subsemiring.subset_closure
    · exact .inl h
    · obtain ⟨b,rfl⟩ := sq a ha
      exact .inr ⟨C b,map_pow _ _ _⟩
    · exact .inr ⟨u,rfl⟩
  apply Subsemiring.closure_mono
  rintro p (h|h)
  · exact .inl h
  exact .inr (.inr h)

theorem sos_mul {A : Type*} [CommRing A] {a b : A}
    (h : IsSumSq a) (g : IsSumSq b) : IsSumSq (a*b) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | sq_add x s _ ih =>
    rw [add_mul]
    apply IsSumSq.add _ ih
    clear ih
    induction g with
    | zero => rw [mul_zero]; exact .zero
    | sq_add y t _ ht =>
      rw [mul_add,mul_mul_mul_comm x x y y]
      exact .sq_add _ _ ht

private theorem as_sum {A : Type*} [CommRing A] {a : A} (h : IsSumSq a) :
    ∃ m : ℕ, ∃ f : Fin m → A, a = ∑ i, (f i)^2 := by
  induction h with
  | zero => exact ⟨0,fun _ => 0,by simp⟩
  | sq_add x s _ ih =>
    obtain ⟨m,f,rfl⟩ := ih
    exact ⟨m+1,Fin.cons x f,by simp [Fin.sum_univ_succ,sq]⟩

theorem sos_empty (sq : Squares k) {a : Poly n k} (h : a ∈ S ∅) : IsSumSq a := by
  rw [scalar_free sq,cone] at h
  induction h using Subsemiring.closure_induction with
  | mem z hz =>
    obtain ⟨t,rfl⟩ := hz.resolve_left (Set.not_mem_empty _)
    simpa [pow_two] using IsSumSq.sq_add t 0 .zero
  | zero => exact .zero
  | one => simpa using IsSumSq.sq_add (1 : Poly n k) 0 .zero
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact sos_mul a b

private theorem head_mem {I : Ideal (Poly n k)} (h : RealIdeal I)
    (p a : Poly n k) (ha : IsSumSq a) (e : p^2 + a ∈ I) : p ∈ I := by
  obtain ⟨m,f,rfl⟩ := as_sum ha
  have g := h (m+1) (Fin.cons p f) (fun _ => 1) (fun _ => one_ne_zero)
  simpa using g (by simpa [Fin.sum_univ_succ] using e) 0

theorem real_radical (sq : Squares k) {I : Ideal (Poly n k)} (h : RealIdeal I)
    {p : Poly n k} (hp : Radical (S ∅) I p) : p ∈ I := by
  obtain ⟨m,hm,a,ha,he⟩ := hp
  rw [Nat.mul_comm,pow_mul] at he
  have z := head_mem h _ _ (sos_empty sq ha) he
  clear he
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simpa using z
    | succ m =>
      apply ih (by omega)
      apply head_mem h _ 0 .zero
      rw [add_zero,pow_two,← pow_add,show m+1+(m+1) = m+1+1+m by omega,pow_add]
      exact I.mul_mem_right _ z

def zeros (I : Ideal (Poly n k)) : Set (Fin n → k) :=
  {x | ∀ p ∈ I, eval₂Hom (RingHom.id k) x p = 0}

theorem real_iff (sq : Squares k) (points : PrimePoints n (RingHom.id k))
    (I : Ideal (Poly n k)) : I = vanishing (RingHom.id k) (zeros I) ↔ RealIdeal I := by
  constructor
  · intro e
    exact e.symm ▸ vanishing_real _ _
  intro h
  apply le_antisymm
  · exact fun p hp x hx => hx p hp
  intro p hp
  apply real_radical sq h
  have g := (nullstellensatz (j := RingHom.id k) (G := (I : Set (Poly n k))) (p := p)
    (fun _ _ h => h) points Set.finite_empty).mp (fun x hx => hp x hx.2)
  rwa [Ideal.span_eq] at g

theorem weak_certificate (sq : Squares k) (points : PrimePoints n (RingHom.id k))
    {F G : Set (Poly n k)} (hf : F.Finite) (H : Finset (Poly n k)) :
    (¬ ∃ x, Locus (RingHom.id k) F G x ∧ ∀ h ∈ H, eval₂Hom (RingHom.id k) x h ≠ 0) ↔
    ∃ c ∈ cone F, ∃ u ∈ Ideal.span G, ∃ m : ℕ, 0 < m ∧
      c + u + (∏ h ∈ H, h)^(2*m) = 0 := by
  let D := ∏ h ∈ H, h
  have test (x : Fin n → k) : eval₂Hom (RingHom.id k) x D ≠ 0 ↔
      ∀ h ∈ H, eval₂Hom (RingHom.id k) x h ≠ 0 := by
    rw [show D = _ from rfl,map_prod,Finset.prod_ne_zero_iff]
  have empty : (¬ ∃ x, Locus (RingHom.id k) F G x ∧ ∀ h ∈ H, eval₂Hom (RingHom.id k) x h ≠ 0) ↔
      ∀ x, Locus (RingHom.id k) F G x → eval₂Hom (RingHom.id k) x D = 0 := by
    simp only [← test,not_exists,not_and,not_not]
  rw [empty,nullstellensatz (fun _ _ h => h) points hf,scalar_free sq]
  constructor
  · rintro ⟨m,hm,c,hc,h⟩
    exact ⟨c,hc,_,(Ideal.span G).neg_mem h,m,hm,by unfold D; ring⟩
  rintro ⟨c,hc,u,hu,m,hm,e⟩
  refine ⟨m,hm,c,hc,?_⟩
  have eq : D^(2*m)+c = -u := by
    rw [eq_neg_iff_add_eq_zero,add_assoc,add_comm]
    exact e
  rw [eq]
  exact (Ideal.span G).neg_mem hu

end Dissertation.Positiv
