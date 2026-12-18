import SurrealAnalysis.RealAlgebra.P2RealIdeals
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Colon

/-! Lemma 5. Split a nonprime real ideal by two successive annihilators
in its quotient. No real closure or point-existence theorem is used. -/
noncomputable section
namespace Dissertation.Positiv
open MvPolynomial
variable {n : ℕ} {k : Type*} [LinearOrderedField k] {I : Ideal (Poly n k)}

theorem real_isRadical (h : RealIdeal I) : I.IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).2
  intro x hx
  exact h 1 (fun _ => x) (fun _ => 1) (fun _ => one_ne_zero) (by simpa using hx) 0

theorem real_colon (h : RealIdeal I) (J : Ideal (Poly n k)) : RealIdeal (I.colon J) := by
  intro m f w hw e i
  apply Submodule.mem_colon.mpr
  intro t ht
  have z := I.mul_mem_right t (Submodule.mem_colon.mp e t ht)
  simp only [smul_eq_mul,Finset.sum_mul] at z
  change f i * t ∈ I
  apply h m (fun j => f j * t) w hw _ i
  convert z using 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem below (I J : Ideal (Poly n k)) : I ≤ I.colon J :=
  fun _ h => Submodule.mem_colon.mpr fun t _ => I.mul_mem_right t h

theorem real_split (h : RealIdeal I) (ht : I ≠ ⊤) (hp : ¬ I.IsPrime) :
    ∃ J K : Ideal (Poly n k), I < J ∧ I < K ∧ RealIdeal J ∧ RealIdeal K ∧ I = J ⊓ K := by
  have fail : ¬ ∀ a b, a * b ∈ I → a ∈ I ∨ b ∈ I :=
    fun q => hp ⟨ht,fun {a b} => q a b⟩
  push_neg at fail
  obtain ⟨a,b,e,ha,hb⟩ := fail
  let J := I.colon (Ideal.span {b})
  let K := I.colon J
  have ma : a ∈ J := Ideal.mem_colon_singleton.mpr e
  have mb : b ∈ K := by
    apply Submodule.mem_colon.mpr
    intro x hx
    rw [smul_eq_mul,mul_comm]
    exact Ideal.mem_colon_singleton.mp hx
  refine ⟨J,K,lt_of_le_not_le (below _ _) (fun l => ha (l ma)),
    lt_of_le_not_le (below _ _) (fun l => hb (l mb)),real_colon h _,real_colon h _,
    le_antisymm (le_inf (below _ _) (below _ _)) ?_⟩
  intro x hx
  apply (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).mp (real_isRadical h)
  rw [pow_two]
  exact Submodule.mem_colon.mp hx.2 x hx.1

theorem real_decompose (h : RealIdeal I) :
    ∃ S : Set (Ideal (Poly n k)), S.Finite ∧ (∀ P ∈ S, P.IsPrime ∧ RealIdeal P) ∧ I = sInf S := by
  classical
  have wf : WellFounded ((· > ·) : Ideal (Poly n k) → Ideal (Poly n k) → Prop) :=
    isNoetherian_iff.mp inferInstance
  induction I using wf.induction with
  | h I ih =>
    by_cases ht : I = ⊤
    · exact ⟨∅,Set.finite_empty,by simp,by simp [ht]⟩
    by_cases hp : I.IsPrime
    · exact ⟨{I},Set.finite_singleton _,by simpa using And.intro hp h,by simp⟩
    obtain ⟨J,K,l,r,u,v,e⟩ := real_split h ht hp
    obtain ⟨S,s,a,b⟩ := ih J l u
    obtain ⟨T,t,c,d⟩ := ih K r v
    exact ⟨S ∪ T,s.union t,fun P m => m.elim (a P) (c P),by rw [sInf_union,e,b,d]⟩

theorem real_iff_finite_primes (ht : I ≠ ⊤) :
    RealIdeal I ↔ I.IsRadical ∧ ∃ S : Set (Ideal (Poly n k)), S.Finite ∧ S.Nonempty ∧
      (∀ P ∈ S, P.IsPrime ∧ RealIdeal P) ∧ I = sInf S := by
  constructor
  · intro h
    obtain ⟨S,s,a,b⟩ := real_decompose h
    refine ⟨real_isRadical h,S,s,Set.nonempty_iff_ne_empty.mpr ?_,a,b⟩
    intro e
    exact ht (by rw [b,e,sInf_empty])
  rintro ⟨_,S,_,_,a,rfl⟩ m f w hw e i
  apply Submodule.mem_sInf.mpr
  intro P p
  exact (a P p).2 m f w hw (sInf_le p e) i

end Dissertation.Positiv
