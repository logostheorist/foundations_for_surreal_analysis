import SurrealAnalysis.Runs.P2SignOmegaRuns
import SurrealAnalysis.Runs.P2SignConcat
import SurrealAnalysis.Ordinals.OmegaExamples

/-! From the individual sign rule of Gonshor, Theorem 5.11(a), to
the grouped formula. The theorem is an explicit premise at the last step.
Arithmetic concerns ordinal lengths and all signs are actual quotient signs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Omega
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.SurdReview (omegaMap)
open Dissertation.CutReview (om_zero)
open Ordinal Order Pairs

variable (x : Surreal.{u})

def tail := joinPairs (plusWidth x) (minusWidth x) (phi x)
def grouped := concat (child 0 true) (tail x)

theorem length_tail : length (tail x) = total x (length x) := by
  rw [tail,length_joinPairs]
  change offsets (plusWidth x) (minusWidth x) (phi x) = _
  rw [← total_offsets,phi,← size_eq_count,start_size]
  rfl

theorem single_length : length (child (0 : Surreal.{u}) true) = 1 := by simp

theorem length_grouped : length (grouped x) = 1 + total x (length x) := by
  rw [grouped,length_concat,single_length,length_tail]

theorem first_plus : (word (grouped x)).plus 0 = true := by
  have t := (concat_left (child 0 true) (tail x)).2 0
    (show 0 < length (child (0 : Surreal.{u}) true) from zero_lt_one.trans_eq single_length.symm)
  exact t.symm.trans (by simpa only [Dissertation.B060.length_zero] using (last_sign (0 : Surreal.{u}) true))

theorem tail_sign {k d : Ordinal.{u}} (hk : k < length x)
    (l : total x k ≤ d) (r : d < total x (succ k)) :
    (word (tail x)).plus d = (word x).plus k := by
  have lt := r.trans_le ((normal_total x).monotone (succ_le_iff.mpr hk))
  have t : d < offsets (plusWidth x) (minusWidth x) (phi x) :=
    lt.trans_eq ((length_tail x).symm.trans (length_joinPairs _ _ _))
  rw [tail, Bool.eq_iff_iff, read_joinPairs t, plus_iff x hk]
  simp_rw [offset_eq, ← middle_eq, ← total_offsets, ← mid_total]
  constructor
  · rintro ⟨i,hi,a,b⟩
    refine ⟨i,hi,le_of_not_gt (fun h => r.not_le ?_),lt_of_not_ge (fun h => b.not_le ?_)⟩
    · exact ((normal_total x).monotone (succ_le_iff.mpr h)).trans a
    · exact ((normal_total x).monotone h).trans l
  · rintro ⟨i,hi,a,b⟩
    exact ⟨i,hi,((normal_total x).monotone a).trans l,
      r.trans_le ((normal_total x).monotone (succ_le_iff.mpr b))⟩

/-- The cited sign rule in positional form. Each input sign after `p`
previous pluses contributes a run of the same sign of length ω^(p+1).
The offsets start after the single initial plus. -/
structure Individual (y : Surreal.{u}) : Prop where
  length_eq : length y = 1 + total x (length x)
  first : (word y).plus 0 = true
  run : ∀ k < length x, ∀ d, total x k ≤ d → d < total x (succ k) →
    (word y).plus (1+d) = (word x).plus k

theorem grouped_individual : Individual x (grouped x) := by
  refine ⟨length_grouped x,first_plus x,?_⟩
  intro k hk d l r
  have h : d < length (tail x) :=
    r.trans_le (((normal_total x).monotone (succ_le_iff.mpr hk)).trans_eq (length_tail x).symm)
  have e := concat_right (child 0 true) (tail x) _ h
  rw [single_length] at e
  exact e.trans (tail_sign x hk l r)

theorem run_at {i d : Ordinal.{u}} (h : d < total x i) :
    ∃ k < i, total x k ≤ d ∧ d < total x (succ k) := by
  induction i using Ordinal.limitRecOn with
  | H₁ => rw [total,sum_zero] at h; exact (h.not_le (Ordinal.zero_le _)).elim
  | H₂ i ih =>
    rcases lt_or_ge d (total x i) with l|l
    · obtain ⟨j,jl,a,b⟩ := ih l
      exact ⟨j,jl.trans (lt_succ _),a,b⟩
    exact ⟨i,lt_succ _,l,h⟩
  | H₃ i l ih =>
    rw [(normal_total x).apply_of_isLimit l] at h
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup.mp h
    obtain ⟨k,b,a,c⟩ := ih j j.property hj
    exact ⟨k,b.trans j.property,a,c⟩

theorem individual_unique {y z : Surreal.{u}} (a : Individual x y) (b : Individual x z) :
    y = z := by
  have e := a.length_eq.trans b.length_eq.symm
  refine prefix_unique ⟨e.le,?_⟩ (extends_refl _) e
  intro i h
  rcases eq_or_ne i 0 with rfl|p
  · exact a.first.trans b.first.symm
  have g := Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr
    (lt_of_le_of_ne (Ordinal.zero_le i) p.symm))
  have t := (add_lt_add_iff_left 1).mp (g.trans_lt (h.trans_eq a.length_eq))
  obtain ⟨k,hk,l,r⟩ := run_at x t
  rw [← g,a.run k hk _ l r,b.run k hk _ l r]

theorem individual_iff {y : Surreal.{u}} : Individual x y ↔ y = grouped x :=
  ⟨fun h => individual_unique x h (grouped_individual x),fun e => e.symm ▸ grouped_individual x⟩

/-- Conditional only on the cited individual sign rule at this input. -/
theorem omega_grouped (gonshor : Individual x (omegaMap x)) : omegaMap x = grouped x :=
  (individual_iff x).mp gonshor

/-- The corrected formula at zero needs no sign-rule premise. -/
theorem omega_grouped_zero : omegaMap (0 : Surreal.{u}) = grouped 0 := by
  apply omega_grouped
  constructor
  · rw [om_zero,← Dissertation.SurdReview.emb_unit,Dissertation.B060.length_ordinal,
      Dissertation.B060.length_zero,total,sum_zero,add_zero]
  · have p := visible (zero_prefix (omegaMap (0 : Surreal.{u}))) (by rw [om_zero]; exact zero_lt_one)
    rw [Dissertation.B060.length_zero,Word.sym] at p
    split at p <;> simp_all
  · intro k h
    rw [Dissertation.B060.length_zero] at h
    exact (h.not_le (Ordinal.zero_le _)).elim

end Dissertation.Phase2.Signs.Omega
