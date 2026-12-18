import SurrealAnalysis.Trees.P2SignSequence
import SurrealAnalysis.Uniformity.P2CompoundUniform
import SurrealAnalysis.Gaps.P2CuestaExamples
import SurrealAnalysis.Ordinals.Selectors
import SurrealAnalysis.Limits.Continuity

/-! §3.1. Equal values on arbitrary representations, exact witnesses for
the failure of comparison with the canonical-input family, the rational
step, and the omega discontinuity estimate. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds
open Dissertation.SurdReview Dissertation.B060 Dissertation.Phase2.Cuesta
open Dissertation.Selectors Dissertation.Limits

def halfCut : Sides.{u} := ⟨{0},{1}⟩
def quarterCut : Sides.{u} := ⟨{1/4},{3/4}⟩

theorem half_value : Presents halfCut.{u} (1/2) := by
  refine ⟨?_,fun _ h => ?_⟩
  · norm_num [halfCut,Between]
  rw [half_length]
  exact interior_length (h.1 _ rfl) (h.2 _ rfl)

theorem quarter_value : Presents quarterCut.{u} (1/2) := by
  refine cofinal_value half_value ⟨?_,?_⟩ ?_
  · rintro _ rfl
    exact ⟨_,rfl,by norm_num⟩
  · rintro _ rfl
    exact ⟨_,rfl,by norm_num⟩
  · norm_num [quarterCut,Between]

theorem canonical_half : canonical (1/2 : Surreal.{u}) = halfCut := by
  have lt (t : Surreal.{u}) (pt : Prior t (1/2)) : t = -1 ∨ t = 0 ∨ t = 1 := by
    have l := prior_shorter pt
    rw [half_length,← mem_prior,day_two_prior] at l
    exact l
  have pos : (0 : Surreal.{u}) < 1/2 := by norm_num
  have low : (1/2 : Surreal.{u}) < 1 := by norm_num
  have h0 : Prior (0 : Surreal.{u}) (1/2) :=
    ⟨Dissertation.B025.simplest
      (A := ⟨∅,∅⟩) ⟨⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
        fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩
      ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,pos.ne⟩
  have h1 : Prior (1 : Surreal.{u}) (1/2) :=
    ⟨Dissertation.B025.simplest first_positive
      ⟨fun t e => (show t = 0 from e).trans_lt pos,fun _ h => False.elim h⟩,low.ne'⟩
  unfold halfCut canonical
  congr 1
  · ext t
    change Prior t (1/2) ∧ t < 1/2 ↔ t = 0
    refine ⟨fun h => ?_,fun h => h.symm ▸ ⟨h0,pos⟩⟩
    rcases lt t h.1 with rfl|rfl|rfl
    · have h' := Dissertation.B025.canonical_interval.mpr h.1.1
      exact (pos.not_le (h'.2 0 ⟨⟨Signs.zero_prefix _,by norm_num⟩,by norm_num⟩).le).elim
    · rfl
    · exact (low.not_le h.2.le).elim
  · ext t
    change Prior t (1/2) ∧ 1/2 < t ↔ t = 1
    refine ⟨fun h => ?_,fun h => h.symm ▸ ⟨h1,low⟩⟩
    rcases lt t h.1 with rfl|rfl|rfl
    · exact ((neg_lt_zero.mpr zero_lt_one).not_le (pos.trans h.2).le).elim
    · exact (pos.not_le h.2.le).elim
    · rfl

def negative (v : Surreal.{u}) := -(v^2)-1

def negativeCut (A : Sides.{u}) : Sides.{u} := ⟨negative '' A.L,∅⟩

theorem negative_uniform (A : Sides.{u}) : Presents (negativeCut A) 0 := by
  refine ⟨⟨?_,fun _ h => False.elim h⟩,fun _ _ => ?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact sub_neg.mpr ((neg_nonpos.mpr (sq_nonneg v)).trans_lt zero_lt_one)
  · rw [length_zero]
    exact Ordinal.zero_le _

theorem empty_uniform : Presents (⟨∅,∅⟩ : Sides.{u}) 0 :=
  ⟨⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
    fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩

theorem negative_comparison :
    (negativeCut (canonical (1/2 : Surreal.{u}))).L = {-1} ∧
    (negativeCut quarterCut.{u}).L = {-17/16} ∧
    ¬Dominates (negativeCut quarterCut.{u}) (negativeCut (canonical (1/2))) := by
  rw [canonical_half]
  have a : (negativeCut halfCut.{u}).L = {-1} := by
    norm_num [negativeCut,halfCut,negative]
  have b : (negativeCut quarterCut.{u}).L = {-17/16} := by
    norm_num [negativeCut,quarterCut,negative]
  refine ⟨a,b,fun d => ?_⟩
  obtain ⟨y,hy,h⟩ := d.1 (-1) (a.symm ▸ (rfl : (-1 : Surreal.{u}) ∈ ({-1} : Set _)))
  rw [b] at hy
  rw [show y = -17/16 from hy] at h
  norm_num at h

theorem different_intervals :
    Between (negativeCut quarterCut.{u}) (-1) ∧
    ¬Between (negativeCut (canonical (1/2 : Surreal.{u}))) (-1) := by
  have h := negative_comparison.{u}
  refine ⟨⟨?_,fun _ he => False.elim he⟩,fun b => ?_⟩
  · intro t ht
    rw [h.2.1] at ht
    rw [show t = -17/16 from ht]
    norm_num
  · exact (lt_irrefl _ (b.1 (-1) (by rw [h.1]; rfl)))

theorem rational_step (x : Surreal.{u}) :
    0 < 1+x^2 ∧ Presents (single (x/(1+x^2))) (step x) := by
  have p : 0 < 1+x*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg x)
  rw [pow_two]
  exact rational_cut x _ (div_mul_cancel₀ _ p.ne')

theorem step_discontinuous : ¬AtPoint step.{u} 0 := by
  apply (negation _ _).mpr
  refine ⟨1,zero_lt_one,fun t ht => ⟨-(t/2),?_,?_⟩⟩
  · rw [zero_sub,neg_neg,abs_of_pos (half_pos ht)]
    exact half_lt_self ht
  · simp [step,neg_lt_zero.mpr (half_pos ht)]

theorem omega_half (x t : Surreal.{u}) (ht : 0 < t) :
    0 < omegaMap x ∧ 0 < |x-(x+t/2)| ∧ |x-(x+t/2)| < t ∧
      omegaMap x < |omegaMap x - omegaMap (x+t/2)| :=
  omega_witness om_pos (fun _ _ h => by simpa using scale_jump h 2)
    x _ _ (half_pos ht) (half_lt_self ht)

theorem nowhere_continuous (x : Surreal.{u}) : ¬AtPoint omegaMap x :=
  omega_discontinuous x

end Dissertation.Phase2.Compounds
