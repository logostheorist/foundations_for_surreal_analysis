import SurrealAnalysis.ExponentTheory.P2WitnessExamples
import SurrealAnalysis.Exponential.P2SignGDyadic

/-! The part of the first fixed-point interval used in axiom (15).
First determine g at positive integer multiples of the reciprocal of
omega. Above all of them the canonical cut argument fixes every
positive input below one. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open Dissertation.B060 Dissertation.SurdReview Dissertation.LeaderGraph
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Growth
open Dissertation.B045
local notation "r" => omegaMap (-1)

def tiny (n : ℕ) : Surreal.{u} := n * r
def tinySides (n : ℕ) : Sides.{u} := ⟨{tiny n},{x | ∃ m : ℕ, x = 1/2^m}⟩

theorem tiny_zero : tiny.{u} 0 = 0 := by simp [tiny]
theorem tiny_succ (n : ℕ) : tiny.{u} (n+1) = tiny n + r := by
  rw [tiny,tiny,Nat.cast_succ,add_mul,one_mul]
theorem tiny_mono : StrictMono tiny.{u} :=
  strictMono_nat_of_lt_succ fun n => (lt_add_of_pos_right _ (omega_pos _)).trans_eq
    (tiny_succ n).symm

theorem tiny_nonneg (n : ℕ) : 0 ≤ tiny.{u} n :=
  tiny_zero.ge.trans (tiny_mono.monotone (Nat.zero_le _))

theorem tiny_lt (n m : ℕ) : tiny.{u} n < 1/2^m := by
  apply (lt_div_iff₀ (by positivity : (0 : Surreal.{u}) < 2^m)).mpr
  have e := Dissertation.ExponentGuard.gap (show (-1 : Surreal.{u}) < 0 from neg_lt_zero.mpr zero_lt_one) (n * 2^m)
  rw [Dissertation.ExpDiagram.unit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_right_comm] at e
  exact e

theorem tiny_first : Presents (tinySides.{u} 0) r := by
  have q := omega_uniform (negative_cut (1 : Ordinal.{u}))
  rw [emb_unit] at q
  apply cofinal_value q
  · constructor
    · rintro _ (e|⟨_,a,_,_⟩)
      · exact ⟨_,rfl,by rw [e,tiny_zero]⟩
      exact False.elim a
    rintro _ ⟨_,⟨b,l,rfl⟩,n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,by rw [Ordinal.lt_one_iff_zero.mp l,Dissertation.B049.emb_zero,neg_zero,
      Dissertation.ExpDiagram.unit]⟩
  constructor
  · rintro _ e
    rw [Set.mem_singleton_iff.mp e,tiny_zero]
    exact omega_pos _
  rintro _ ⟨n,rfl⟩
  simpa only [tiny,Nat.cast_one,one_mul] using tiny_lt.{u} 1 n

theorem tiny_cut (n : ℕ) : Presents (tinySides.{u} n) (tiny (n+1)) := by
  induction n with
  | zero =>
    simpa only [tiny_succ,tiny_zero,zero_add] using tiny_first.{u}
  | succ n ih =>
    rw [tiny_succ (n+1)]
    apply cofinal_value (Arithmetic.sum_uniform ih tiny_first)
    · constructor
      · rintro _ (⟨_,h,rfl⟩|⟨_,h,rfl⟩)
        · exact ⟨_,rfl,by rw [Set.mem_singleton_iff.mp h,tiny_succ]⟩
        exact ⟨_,rfl,by simp only [Set.mem_singleton_iff.mp h,tiny_zero,add_zero,le_refl]⟩
      rintro _ (⟨_,⟨m,rfl⟩,rfl⟩|⟨_,⟨m,rfl⟩,rfl⟩)
      · exact ⟨_,⟨m,rfl⟩,le_add_of_nonneg_right (omega_pos _).le⟩
      exact ⟨_,⟨m,rfl⟩,le_add_of_nonneg_left (tiny_nonneg _)⟩
    constructor
    · rintro _ h
      rw [Set.mem_singleton_iff.mp h]
      exact lt_add_of_pos_right _ (omega_pos _)
    rintro _ ⟨m,rfl⟩
    rw [← tiny_succ]
    exact tiny_lt _ _

theorem tiny_positive (n : ℕ) : 0 < tiny.{u} (n+1) :=
  tiny_zero.ge.trans_lt (tiny_mono (Nat.succ_pos n))

theorem tiny_leader (n : ℕ) : Leader (tiny.{u} (n+1)) (-1) := by
  refine ⟨⟨n+1,?_⟩,⟨1,?_⟩⟩
  · rw [abs_of_pos (tiny_positive _),abs_of_pos (omega_pos _),tiny]
  rw [abs_of_pos (tiny_positive _),abs_of_pos (omega_pos _),Nat.cast_one,one_mul,tiny_succ]
  exact le_add_of_nonneg_left (tiny_nonneg _)

theorem tiny_value (n : ℕ) : g (tiny.{u} (n+1)) = tiny n := by
  induction n with
  | zero => rw [tiny_succ,tiny_zero,zero_add,reciprocal]
  | succ n ih =>
    have h := g_uniform (tiny_positive (n+1)) (tiny_leader (n+1)) (tiny_cut (n+1))
    apply unique_value h
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro z (e|⟨_,l,_,rfl⟩)
      · rw [Set.mem_singleton_iff.mp e]
        exact (neg_lt_zero.mpr zero_lt_one).trans (tiny_positive _)
      rw [Set.mem_singleton_iff.mp l,ih]
      exact tiny_mono (Nat.lt_succ_self _)
    · rintro _ ⟨_,⟨m,rfl⟩,rfl⟩
      rw [dyadic_fixed]
      exact tiny_lt _ _
    intro z l
    apply (tiny_cut n).2
    constructor
    · rintro _ e
      rw [Set.mem_singleton_iff.mp e,← ih]
      exact l.1 _ (.inr ⟨_,rfl,tiny_positive _,rfl⟩)
    rintro _ ⟨m,rfl⟩
    exact l.2 _ ⟨_,⟨m,rfl⟩,(dyadic_fixed m).symm⟩

end Dissertation.Phase2.Witness.Omega
