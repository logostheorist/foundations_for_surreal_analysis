import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Order.Zorn
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Tactic.Ring

/-! B163. Algebraic separation for the semialgebraic Nullstellensatz.
Stengle (1974), Definition 5 and Proposition 2. We maximize among ideals
avoiding a multiplicative set, then prove the required radical property. -/
noncomputable section
namespace Dissertation.Positiv
variable {A : Type*} [CommRing A]

def Radical (S : Subsemiring A) (I : Ideal A) (h : A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ a ∈ S, h^(2*m) + a ∈ I

def IsRadicalFor (S : Subsemiring A) (J : Ideal A) : Prop :=
  ∀ f, Radical S J f ↔ f ∈ J

variable (S : Subsemiring A)

private theorem even_mem (t : A) (n : ℕ) (hs : ∀ r : A, r^2 ∈ S) :
    t^(2*n) ∈ S := by
  rw [pow_mul]
  exact S.pow_mem (hs t) n

/-- Index zero supplies the unit of the multiplicative set. -/
def testSet (hs : ∀ r : A, r^2 ∈ S) (h : A) : Submonoid A where
  carrier := {z | ∃ m : ℕ, ∃ a ∈ S, h^(2*m) + a = z}
  one_mem' := ⟨0,0,S.zero_mem,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m,a,ha,rfl⟩ ⟨n,b,hb,rfl⟩
    refine ⟨m+n,h^(2*m)*b + a*h^(2*n) + a*b,
      S.add_mem (S.add_mem (S.mul_mem (even_mem S h m hs) hb)
        (S.mul_mem ha (even_mem S h n hs))) (S.mul_mem ha hb),?_⟩
    rw [Nat.mul_add,pow_add]
    ring

variable {S} {I J : Ideal A} {h : A}

theorem avoids_iff (hs : ∀ r : A, r^2 ∈ S) :
    Disjoint (I : Set A) (testSet S hs h : Set A) ↔ ¬ Radical S I h := by
  rw [Set.disjoint_left]
  constructor
  · rintro d ⟨m,_,a,ha,hi⟩
    exact d hi ⟨m,a,ha,rfl⟩
  · rintro no _ hi ⟨m,a,ha,rfl⟩
    apply no
    refine ⟨m+1,Nat.succ_pos _,h^2*a,S.mul_mem (hs h) ha,?_⟩
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm (h^(2*m)),← mul_add]
    exact I.mul_mem_left _ hi

private theorem maximal_avoiding (D : Submonoid A) (hd : Disjoint (I : Set A) D) :
    ∃ J : Ideal A, I ≤ J ∧ Disjoint (J : Set A) D ∧
      ∀ L : Ideal A, J < L → ¬ Disjoint (L : Set A) D := by
  obtain ⟨J,le,m⟩ := zorn_le_nonempty₀ {L : Ideal A | Disjoint (L : Set A) D}
    (fun c hc chain y hy => by
      refine ⟨sSup c,Set.disjoint_left.mpr ?_,fun _ => le_sSup⟩
      intro z hz hd'
      obtain ⟨L,hL,mem⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ chain.directedOn).mp hz
      exact Set.disjoint_left.mp (hc hL) mem hd') I hd
  exact ⟨J,le,m.prop,fun L lt d => lt.not_le (m.2 d lt.le)⟩

/-- An ideal maximal among those missing the test set absorbs f
whenever it contains f² + a with a in S. -/
private theorem square_step (hs : ∀ r : A, r^2 ∈ S)
    (d : Disjoint (J : Set A) (testSet S hs h))
    (mx : ∀ L : Ideal A, J < L → ¬ Disjoint (L : Set A) (testSet S hs h))
    {f a : A} (ha : a ∈ S) (hf : f^2 + a ∈ J) : f ∈ J := by
  by_contra no
  have larger : J < J ⊔ Ideal.span {f} := Submodule.lt_sup_iff_not_mem.mpr no
  obtain ⟨z,hz,ht⟩ := Set.not_disjoint_iff.mp (mx _ larger)
  change z ∈ J ⊔ Ideal.span {f} at hz
  rw [sup_comm,Ideal.mem_span_singleton_sup] at hz
  obtain ⟨c,b,hb,eq⟩ := hz
  have u : z*z + c^2*a ∈ J := by
    rw [← eq]
    have id : (c*f+b)*(c*f+b) + c^2*a = c^2*(f^2+a) + (2*c*f+b)*b := by ring
    rw [id]
    exact J.add_mem (J.mul_mem_left _ hf) (J.mul_mem_left _ hb)
  obtain ⟨n,t,ht',e⟩ := (testSet S hs h).mul_mem ht ht
  exact Set.disjoint_left.mp d u ⟨n,t+c^2*a,S.add_mem ht' (S.mul_mem (hs c) ha),
    by rw [← add_assoc,e]⟩

theorem prime_separation (hs : ∀ r : A, r^2 ∈ S) (no : ¬ Radical S I h) :
    ∃ J : Ideal A, I ≤ J ∧ J.IsPrime ∧ IsRadicalFor S J ∧ h ∉ J := by
  obtain ⟨J,le,d,mx⟩ := maximal_avoiding _ ((avoids_iff hs).mpr no)
  have prime := J.isPrime_of_maximally_disjoint _ d mx
  have rad : IsRadicalFor S J := by
    intro f
    constructor
    · rintro ⟨m,_,a,ha,hf⟩
      rw [Nat.mul_comm,pow_mul] at hf
      exact prime.mem_of_pow_mem m (square_step hs d mx ha hf)
    · intro hf
      exact ⟨1,one_pos,0,S.zero_mem,by simpa [pow_two] using J.mul_mem_left f hf⟩
  exact ⟨J,le,prime,rad,fun mem => (avoids_iff hs).mp d ((rad h).mpr mem)⟩

end Dissertation.Positiv
