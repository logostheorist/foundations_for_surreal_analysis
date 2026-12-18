import SurrealAnalysis.RealAlgebra.Radical
import Mathlib.Algebra.Order.Field.Basic

/-! The sign argument works in any commutative ring with a subsemiring
containing all squares. Coefficients and evaluation are handled in RealLocus. -/
noncomputable section
namespace Dissertation.Positiv
variable {A L : Type*} [CommRing A] [LinearOrderedCommRing L]

/-- Elements of S + I. -/
def preordering (S : Subsemiring A) (I : Ideal A) : Set A :=
  {q | ∃ a ∈ S, ∃ i ∈ I, a + i = q}

def NonnegCert (P : Set A) (p : A) : Prop :=
  ∃ q₁ ∈ P, ∃ q₂ ∈ P, ∃ s : ℕ, 0 < s ∧ q₁*p = p^(2*s) + q₂

def StrictCert (P : Set A) (p : A) : Prop :=
  ∃ q₁ ∈ P, ∃ q₂ ∈ P, q₁*p = 1 + q₂

variable {S : Subsemiring A} {I : Ideal A} {p q : A}

def Split (S : Subsemiring A) (p q : A) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, q = a - p*b

theorem split_base (p : A) (h : q ∈ S) : Split S p q :=
  ⟨q,h,0,S.zero_mem,by simp⟩

theorem split_neg (S : Subsemiring A) (p : A) : Split S p (-p) :=
  ⟨0,S.zero_mem,1,S.one_mem,by simp⟩

theorem split_add {r : A} (u : Split S p q) (v : Split S p r) : Split S p (q+r) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := u
  obtain ⟨c,hc,d,hd,rfl⟩ := v
  exact ⟨a+c,S.add_mem ha hc,b+d,S.add_mem hb hd,by ring⟩

theorem split_mul {r : A} (hs : p^2 ∈ S) (u : Split S p q) (v : Split S p r) :
    Split S p (q*r) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := u
  obtain ⟨c,hc,d,hd,rfl⟩ := v
  exact ⟨a*c+p^2*(b*d),S.add_mem (S.mul_mem ha hc) (S.mul_mem hs (S.mul_mem hb hd)),
    a*d+b*c,S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc),by ring⟩

theorem rearrange {t : A} (u : Split S p q) (v : t + q ∈ I) :
    ∃ q₁ ∈ preordering S I, ∃ q₂ ∈ preordering S I, q₁*p = t + q₂ := by
  obtain ⟨a,ha,b,hb,eq⟩ := u
  refine ⟨b,⟨b,hb,0,I.zero_mem,add_zero _⟩,
    a + -(t+q),⟨a,ha,_,I.neg_mem v,rfl⟩,?_⟩
  rw [eq]
  ring

/-- Evaluation is sound for every generator, including the ideal summand. -/
theorem preordering_nonneg {f : A →+* L} (pos : ∀ a ∈ S, 0 ≤ f a)
    (van : ∀ u ∈ I, f u = 0) (hq : q ∈ preordering S I) : 0 ≤ f q := by
  obtain ⟨a,ha,i,hi,rfl⟩ := hq
  rw [map_add,van i hi,add_zero]
  exact pos a ha

/-- No real-closedness or transfer input is needed for either converse. -/
theorem nonneg_sound {P : Set A} (f : A →+* L) (pos : ∀ a ∈ P, 0 ≤ f a)
    (cert : NonnegCert P p) : 0 ≤ f p := by
  obtain ⟨b,hb,c,hc,s,_,e⟩ := cert
  have eq := congrArg f e
  rw [map_mul,map_add,map_pow,pow_mul] at eq
  apply le_of_not_gt
  intro neg
  have hp : 0 < (f p ^ 2) ^ s := pow_pos (sq_pos_of_ne_zero neg.ne) _
  exact (add_pos_of_pos_of_nonneg hp (pos c hc)).not_le
    (eq.symm.trans_le (mul_nonpos_of_nonneg_of_nonpos (pos b hb) neg.le))

theorem strict_sound {P : Set A} (f : A →+* L) (pos : ∀ a ∈ P, 0 ≤ f a)
    (cert : StrictCert P p) : 0 < f p := by
  obtain ⟨b,hb,c,hc,e⟩ := cert
  have eq := congrArg f e
  rw [map_mul,map_add,map_one] at eq
  apply lt_of_not_ge
  intro le
  exact (add_pos_of_pos_of_nonneg one_pos (pos c hc)).not_le
    (eq.symm.trans_le (mul_nonpos_of_nonneg_of_nonpos (pos b hb) le))

end Dissertation.Positiv
