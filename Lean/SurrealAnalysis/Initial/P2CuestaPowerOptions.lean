import SurrealAnalysis.Initial.P2CuestaFiltration
import Mathlib.Algebra.Order.Field.Subfield

/-! Compare a first outsider x with any a realizing its cut in another
ordered field. Every option for x^n is a polynomial of degree below n.
The corresponding evaluation at a lies on the same side of a^n. -/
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

def MatchesCut (i : F →+* K) (x : Surreal.{u}) (a : K) :=
  ∀ b : F, (b.val < x ↔ i b < a) ∧ (x < b.val ↔ a < i b)

def projects (i : F →+* K) (x : Surreal.{u}) (a : K) (n : ℕ) (b : Surreal.{u})
    (rel : K → K → Prop) :=
  ∃ p : F[X], p.natDegree < n ∧ p.eval₂ F.subtype x = b ∧ rel (p.eval₂ i a) (a^n)

def trial (b : F) (p : F[X]) (n : ℕ) : F[X] := C b * X^n + X * p - C b * p

theorem trial_degree (b : F) {p : F[X]} {n : ℕ} (h : p.natDegree < n) :
    (trial b p n).natDegree < n+1 := by
  have e := natDegree_C_mul_le b (X^n)
  rw [natDegree_X_pow] at e
  have k : (X * p).natDegree ≤ n := natDegree_mul_le.trans (by rw [natDegree_X];omega)
  exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le e k)) ((natDegree_C_mul_le _ _).trans h.le)))

theorem trial_difference (i : F →+* K) (b : F) (p : F[X]) (a : K) (n : ℕ) :
    a^(n+1) - (trial b p n).eval₂ i a = (a - i b)*(a^n - p.eval₂ i a) := by
  simp only [trial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_X_pow]
  ring

theorem trial_value (b : F) {p : F[X]} {z : Surreal.{u}}
    (e : p.eval₂ F.subtype x = z) (n : ℕ) :
    (trial b p n).eval₂ F.subtype x = corner x (x^n) b.val z := by
  simp only [trial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_X_pow,e]
  rfl

theorem power_options (s : First F x) (m : MatchesCut i x a) (n : ℕ) :
    ∃ A : Sides.{u}, Presents A (x^(n+1)) ∧
      (∀ b ∈ A.L, projects i x a (n+1) b (· < ·)) ∧
      (∀ b ∈ A.R, projects i x a (n+1) b (· > ·)) := by
  induction n with
  | zero =>
    simp only [zero_add,pow_one]
    refine ⟨canonical x,canonical_presents x,?_,?_⟩
    · intro b hb
      let q : F := ⟨b,s b hb.1⟩
      exact ⟨C q,by simp,eval₂_C _ _,by rw [eval₂_C,pow_one];exact (m q).1.1 hb.2⟩
    · intro b hb
      let q : F := ⟨b,s b hb.1⟩
      exact ⟨C q,by simp,eval₂_C _ _,by rw [eval₂_C,pow_one];exact (m q).2.1 hb.2⟩
  | succ n ih =>
    obtain ⟨B,hB,l,r⟩ := ih
    rw [pow_succ' x (n+1)]
    refine ⟨_,product_uniform (canonical_presents x) hB,?_,?_⟩
    · rintro _ ⟨b,z,⟨hb,hz⟩|⟨hb,hz⟩,rfl⟩
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := l _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        change _ < a^_
        rw [← sub_pos,trial_difference]
        exact mul_pos (sub_pos.2 ((m q).1.1 hb.2)) (sub_pos.2 k)
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := r _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        change _ < a^_
        rw [← sub_pos,trial_difference]
        exact mul_pos_of_neg_of_neg (sub_neg.2 ((m q).2.1 hb.2)) (sub_neg.2 k)
    · rintro _ ⟨b,z,⟨hb,hz⟩|⟨hb,hz⟩,rfl⟩
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := r _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        change a^_ < _
        rw [← sub_neg,trial_difference]
        exact mul_neg_of_pos_of_neg (sub_pos.2 ((m q).1.1 hb.2)) (sub_neg.2 k)
      · let q : F := ⟨b,s b hb.1⟩
        obtain ⟨p,d,e,k⟩ := l _ hz
        refine ⟨trial q p (n+1),trial_degree q d,trial_value q e _,?_⟩
        change a^_ < _
        rw [← sub_neg,trial_difference]
        exact mul_neg_of_neg_of_pos (sub_neg.2 ((m q).2.1 hb.2)) (sub_pos.2 k)

end Dissertation.Phase2.Cuesta.Ehrlich
