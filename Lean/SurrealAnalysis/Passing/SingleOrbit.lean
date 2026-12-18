import SurrealAnalysis.Passing.PassingFour

/-! B167. The relation Index excludes a step from zero. -/
noncomputable section
universe u
namespace Dissertation.Passing.Single
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.B060 (length)
open Dissertation.LeaderGraph (leader_bound)
open Dissertation.Passing.Iteration

variable {X : ℕ → Surreal.{u}} (h : ∀ i, Index (X i) (X (i+1)))
include h

theorem stable_tail :
    ∃ N, ∀ i ≥ N, length (X i) = length (X N) ∧ |X i| = omegaMap (X (i+1)) := by
  let L := fun i => length (X i)
  have down : Antitone L := antitone_nat_of_succ_le fun i =>
    (leader_bound (h i)).1.trans (leader_bound (h i)).2
  obtain ⟨N,m⟩ := csInf_mem (Set.range_nonempty L)
  have eq (i) (hi : N ≤ i) : L i = L N :=
    (down hi).antisymm (m.trans_le (csInf_le' (s := Set.range L) ⟨i,rfl⟩))
  exact ⟨N,fun i hi => ⟨eq i hi,signed_monomial (h i)
    ((eq (i+1) (hi.trans (Nat.le_succ i))).trans (eq i hi).symm)⟩⟩

theorem repeats {j : ℕ} (fix : omegaMap (X j) = X j) :
    ∀ i ≥ j, X i = X j := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have s : Index (X n) (X j) := by
      rw [ih]
      simpa only [fix] using om_index (X j)
    exact index_unique (h n) s

theorem reaches_iff :
    (∃ j, omegaMap (X j) = X j) ↔ ∃ N, ∀ i ≥ N, 0 < X i := by
  constructor
  · rintro ⟨j,f⟩
    exact ⟨j,fun i hi => (om_pos _).trans_eq (f.trans (repeats h f i hi).symm)⟩
  · rintro ⟨k,p⟩
    obtain ⟨m,t⟩ := stable_tail h
    let n := max k m
    refine ⟨n,fixed_tail (fun i => X (n+i)) ?_⟩
    intro i
    have l := Nat.le_add_right n i
    exact (abs_of_pos (p _ ((le_max_left k m).trans l))).symm.trans
      (t _ ((le_max_right k m).trans l)).2

omit h
theorem zero_test (x : Surreal.{u}) :
    Index x 0 ↔ Dom x 1 ∧ Dom 1 x := by
  have z := omega_ordinal (0 : Ordinal.{u})
  rw [emb_zero, opow_zero, emb_unit] at z
  rw [Index,z]

/-- Gonshor 9.11 supplies the input. The two failures of Dom say that
the starting magnitude is infinite and the repeated term is infinitesimal. -/
theorem gonshor_orbit (a : Surreal.{u}) (sol : a = omegaMap (-a)) :
    ¬ Dom (omegaMap a) 1 ∧ ¬ Dom 1 (-a) ∧
    Index (omegaMap a) a ∧ Index a (-a) ∧ Index (-a) (-a) ∧
    omegaMap (-a) ≠ -a := by
  have p : 0 < a := (om_pos _).trans_eq sol.symm
  have z := omega_ordinal (0 : Ordinal.{u})
  rw [emb_zero,opow_zero,emb_unit] at z
  have big := step p
  have small := step (neg_lt_zero.mpr p)
  rw [z] at big
  rw [z,← sol] at small
  have neg : Dom (-a) a := Dom.of_le (abs_neg a).le
  exact ⟨big,fun t => small (t.trans neg),om_index _,
    by rw [Index,← sol]; exact ⟨Dom.refl _,Dom.refl _⟩,
    by rw [Index,← sol]; exact ⟨neg,Dom.of_le (abs_neg a).symm.le⟩,
    ((neg_lt_zero.mpr p).trans (om_pos _)).ne'⟩

#print axioms stable_tail
#print axioms repeats
#print axioms reaches_iff
#print axioms zero_test
#print axioms gonshor_orbit
end Dissertation.Passing.Single
