import SurrealAnalysis.Paths.P2PathDescent
import SurrealAnalysis.Atomic.P2AtomicAdmission

/-! B233. The actual negative kappa sequence is log-atomic. Use its
admission proof to remove the atomicity premise of the path construction. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue

theorem base_atomic (a : Ordinal.{u}) : Atom (base a) := by
  obtain ⟨z,t⟩ := AtomicAdmission.kappa_level (-Ordinal.toSurreal a)
  change Concrete.native_pair.lambda z = base a at t
  rw [← t]
  refine ⟨Concrete.native_pair.levels.large _,fun n => ?_⟩
  obtain ⟨b,h⟩ := (AtomicAdmission.orbit z n).2
  exact ⟨_,h⟩

abbrev preBM := bm base_atomic.{u}

theorem preBM_spec : Pre preBM.{u} := native_pre base_atomic

theorem path_family (p : RespectsPrefixes (expRelated candidate.{u})) (x : Surreal.{u}) :
    Summation.Summable (value preBM (x := x)) := by
  obtain ⟨_,r,_⟩ := prefix_rank p
  exact native_summability base_atomic r x

def derivative (p : RespectsPrefixes (expRelated candidate.{u})) (x : Surreal.{u}) :=
  Summation.total (path_family p x)

theorem on_atoms (p : RespectsPrefixes (expRelated candidate.{u})) {x : Surreal.{u}}
    (l : Atom x) : derivative p x = preBM x :=
  (Summation.sum_unique (path_family p x)).unique (Summation.total_spec _) (atom_sum preBM_spec l).2

theorem at_omega (p : RespectsPrefixes (expRelated candidate.{u})) :
    derivative p (Ordinal.toSurreal Ordinal.omega0) = 1 := by
  have l := base_atomic.{u} 0
  rw [base,Dissertation.B049.emb_zero,neg_zero,Concrete.initial] at l
  exact (on_atoms p l).trans (bm_omega base_atomic)

end Dissertation.Phase2.Paths
