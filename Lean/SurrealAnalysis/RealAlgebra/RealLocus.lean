import SurrealAnalysis.RealAlgebra.Certificates
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing

/-! Correction 142, Theorem 36(1). Genuine polynomials in n variables.
The only external mathematical input is PrimePoints (Stengle, Proposition 1).
It is a hypothesis, not a Lean axiom. -/
noncomputable section
namespace Dissertation.Positiv
open MvPolynomial

abbrev Poly (n : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Fin n) R

variable {n : ℕ} {R k K : Type*} [LinearOrderedCommRing R]
  [LinearOrderedField k] [LinearOrderedField K]

def Locus (j : R →+* K) (F G : Set (Poly n R)) (x : Fin n → K) : Prop :=
  (∀ f ∈ F, 0 ≤ eval₂Hom j x f) ∧ (∀ g ∈ G, eval₂Hom j x g = 0)

def generators (F : Set (Poly n k)) : Set (Poly n k) :=
  {q | q ∈ F ∨ (∃ c : k, 0 < c ∧ q = C c) ∨ ∃ u, q = u^2}

def S (F : Set (Poly n k)) : Subsemiring (Poly n k) :=
  Subsemiring.closure (generators F)

def P (F G : Set (Poly n k)) := preordering (S F) (Ideal.span G)

variable {F G : Set (Poly n k)} {p : Poly n k} {j : k →+* K} {x : Fin n → K}

theorem square_in (F : Set (Poly n k)) (t : Poly n k) : t^2 ∈ S F :=
  Subsemiring.subset_closure (show t^2 ∈ generators F from .inr (.inr ⟨t,rfl⟩))

theorem scalar_in (F : Set (Poly n k)) {c : k} (h : 0 < c) : C c ∈ S F :=
  Subsemiring.subset_closure (show C c ∈ generators F from .inr (.inl ⟨c,h,rfl⟩))

theorem S_nonneg (ord : StrictMono j) (hx : Locus j F G x) :
    ∀ q ∈ S F, 0 ≤ eval₂Hom j x q := by
  intro q hq
  change q ∈ Subsemiring.closure (generators F) at hq
  induction hq using Subsemiring.closure_induction with
  | mem z hz =>
    rcases hz with h | ⟨c,hc,rfl⟩ | ⟨u,rfl⟩
    · exact hx.1 _ h
    · rw [eval₂Hom_C]
      exact (map_zero j).symm.trans_le (ord hc).le
    · rw [map_pow]
      exact sq_nonneg _
  | zero => rw [map_zero]
  | one => rw [map_one]; exact zero_le_one
  | add _ _ _ _ a b => rw [map_add]; exact add_nonneg a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_nonneg a b

theorem ideal_zero (hx : Locus j F G x) : ∀ q ∈ Ideal.span G, eval₂Hom j x q = 0 := by
  intro q hq
  change q ∈ Submodule.span (Poly n k) G at hq
  induction hq using Submodule.span_induction with
  | mem z hz => exact hx.2 _ hz
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul c z _ a => rw [smul_eq_mul,map_mul,a,mul_zero]

theorem P_nonneg (ord : StrictMono j) (hx : Locus j F G x) :
    ∀ q ∈ P F G, 0 ≤ eval₂Hom j x q :=
  fun _ => preordering_nonneg (S_nonneg ord hx) (ideal_zero hx)

/-- Stengle (1974), Proposition 1, pp. 89–90. Every polynomial outside
a prime S-radical ideal is nonzero at some common zero satisfying F.
The coefficient field is ordered and the evaluation field is its
real closed extension. No sign certificate occurs in this premise. -/
def PrimePoints (n : ℕ) (j : k →+* K) : Prop :=
  ∀ F : Set (Poly n k), F.Finite →
    ∀ J : Ideal (Poly n k), J.IsPrime → IsRadicalFor (S F) J →
      ∀ u : Poly n k, u ∉ J → ∃ x, Locus j F (J : Set (Poly n k)) x ∧ eval₂Hom j x u ≠ 0

/-- Stengle's Theorem 1 on the generators of the equations. -/
theorem nullstellensatz (ord : StrictMono j) (points : PrimePoints n j) (hf : F.Finite) :
    (∀ x, Locus j F G x → eval₂Hom j x p = 0) ↔ Radical (S F) (Ideal.span G) p := by
  constructor
  · intro van
    by_contra no
    obtain ⟨J,le,prime,rad,miss⟩ := prime_separation (square_in F) no
    obtain ⟨y,hy,ne⟩ := points F hf J prime rad p miss
    exact ne (van y ⟨hy.1,fun q hq => hy.2 q (le (Ideal.subset_span hq))⟩)
  · rintro ⟨m,_,a,ha,hm⟩ y hy
    have eq := ideal_zero hy _ hm
    rw [map_add,map_pow,pow_mul] at eq
    by_contra ne
    exact (add_pos_of_pos_of_nonneg (pow_pos (sq_pos_of_ne_zero ne) m)
      (S_nonneg ord hy _ ha)).ne' eq

/-- Adjoining -p gives only A - pB. The square p² belongs to the old semiring. -/
theorem split_adjoined {q : Poly n k} (h : q ∈ S (insert (-p) F)) : Split (S F) p q := by
  change q ∈ Subsemiring.closure (generators (insert (-p) F)) at h
  induction h using Subsemiring.closure_induction with
  | mem z hz =>
    rcases hz with (eq | hf) | hc | hs
    · rw [eq]; exact split_neg _ _
    · exact split_base _ (Subsemiring.subset_closure
        (show z ∈ generators F from .inl hf))
    · exact split_base _ (Subsemiring.subset_closure
        (show z ∈ generators F from .inr (.inl hc)))
    · exact split_base _ (Subsemiring.subset_closure
        (show z ∈ generators F from .inr (.inr hs)))
  | zero => exact split_base _ (S F).zero_mem
  | one => exact split_base _ (S F).one_mem
  | add _ _ _ _ a b => exact split_add a b
  | mul _ _ _ _ a b => exact split_mul (square_in F _) a b

private theorem augmented (hy : Locus j (insert (-p) F) G x) :
    Locus j F G x ∧ eval₂Hom j x p ≤ 0 := by
  have hn := hy.1 (-p) (Set.mem_insert _ _)
  rw [map_neg,neg_nonneg] at hn
  exact ⟨⟨fun f h => hy.1 f (Set.mem_insert_of_mem _ h),hy.2⟩,hn⟩

theorem nonneg_iff (ord : StrictMono j) (points : PrimePoints n j) (hf : F.Finite) :
    (∀ x, Locus j F G x → 0 ≤ eval₂Hom j x p) ↔ NonnegCert (P F G) p := by
  constructor
  · intro h
    have van : ∀ x, Locus j (insert (-p) F) G x → eval₂Hom j x p = 0 := by
      intro y hy
      obtain ⟨l,u⟩ := augmented hy
      exact le_antisymm u (h y l)
    obtain ⟨s,hs,a,ha,eq⟩ := (nullstellensatz ord points (hf.insert (-p))).mp van
    obtain ⟨b,hb,c,hc,e⟩ := rearrange (split_adjoined ha) eq
    exact ⟨b,hb,c,hc,s,hs,e⟩
  · exact fun cert y hy => nonneg_sound _ (P_nonneg ord hy) cert

theorem strict_iff (ord : StrictMono j) (points : PrimePoints n j) (hf : F.Finite) :
    (∀ x, Locus j F G x → 0 < eval₂Hom j x p) ↔ StrictCert (P F G) p := by
  constructor
  · intro h
    have van : ∀ x, Locus j (insert (-p) F) G x → eval₂Hom j x 1 = 0 := by
      intro y hy
      obtain ⟨l,u⟩ := augmented hy
      exact ((h y l).not_le u).elim
    obtain ⟨s,_,a,ha,eq⟩ := (nullstellensatz ord points (hf.insert (-p))).mp van
    rw [one_pow] at eq
    exact rearrange (split_adjoined ha) eq
  · exact fun cert y hy => strict_sound _ (P_nonneg ord hy) cert

/-- Coefficient extension preserves the actual points, not just nonemptiness. -/
theorem map_locus (i : R →+* k) (F G : Set (Poly n R)) :
    Locus j (MvPolynomial.map i '' F) (MvPolynomial.map i '' G) x ↔
      Locus (j.comp i) F G x := by
  simp only [Locus,Set.forall_mem_image,eval₂Hom_map_hom]

def orderedFraction (R k : Type*) [LinearOrderedCommRing R] [LinearOrderedField k]
    [Algebra R k] : Prop := IsFractionRing R k ∧ StrictMono (algebraMap R k)

/-- Theorem 36(1), with input polynomials over R, certificates over its
ordered fraction field k, and solutions in K. The base-change argument
itself works for any coefficient map. Only finiteness of F is used. -/
theorem theorem36 [Algebra R k] (_frac : orderedFraction R k)
    (ord : StrictMono j) (points : PrimePoints n j)
    (F G : Set (Poly n R)) (hf : F.Finite) (_hg : G.Finite) (p : Poly n R) :
    let i := algebraMap R k
    let Q := P (MvPolynomial.map i '' F) (MvPolynomial.map i '' G)
    ((∀ x, Locus (j.comp i) F G x → 0 ≤ eval₂Hom (j.comp i) x p) ↔
      NonnegCert Q (MvPolynomial.map i p)) ∧
    ((∀ x, Locus (j.comp i) F G x → 0 < eval₂Hom (j.comp i) x p) ↔
      StrictCert Q (MvPolynomial.map i p)) := by
  let i := algebraMap R k
  have bound := hf.image (MvPolynomial.map i)
  have a := nonneg_iff (G := MvPolynomial.map i '' G) (p := MvPolynomial.map i p)
    ord points bound
  have b := strict_iff (G := MvPolynomial.map i '' G) (p := MvPolynomial.map i p)
    ord points bound
  simpa only [map_locus,eval₂Hom_map_hom] using And.intro a b

end Dissertation.Positiv
