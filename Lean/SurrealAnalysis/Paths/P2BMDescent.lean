import SurrealAnalysis.Paths.P2BMBase
import SurrealAnalysis.NestedRank.UnitLevels
import SurrealAnalysis.NestedRank.Obstructions

/-! The first path transition need not be a canonical genetic option.
This rules out a literal translation of the path recursion only. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue

open Dissertation.B045.Address
theorem negative_path {a : Surreal.{u}} (h : Atom a) :
    ∃ P : Branch (-a), P.val 0 = -a ∧ ¬ Atom (P.val 0) ∧
      P.val 1 = logValue a ∧ ¬ (word (P.val 1)).Prefix (word (-a)) := by
  have m : -a ∈ terms (-a) := by
    have t : a ∈ terms a := by rw [atomic_term h]; exact rfl
    obtain ⟨⟨e,_⟩,u⟩ := t
    change Scale.term a e = a at u
    have v : Scale.term (-a) e = -a := by
      rw [term_eq,neg_coeff,map_neg,mul_neg,← term_eq,u]
    exact ⟨⟨e,show Scale.term (-a) e ≠ 0 by rw [v]; exact neg_ne_zero.mpr h.1.pos.ne'⟩,v⟩
  have l : ell (-a) = logValue a := by
    unfold ell
    rw [ind_neg h.1.pos.ne']
    exact atomic_ell h
  let f : ℕ → Surreal.{u} := fun n => if n = 0 then -a else logValue^[n] a
  have b : ∀ n, f (n+1) ∈ terms (ell (f n)) := by
    intro n
    cases n with
    | zero => simp [f,l,atomic_term (atomic_log h)]
    | succ n =>
      simp only [f,Nat.succ_ne_zero,if_false]
      rw [atomic_ell (iterate_atom h _),atomic_term (atomic_log (iterate_atom h _)),
        Function.iterate_succ_apply' logValue (n+1)]
      exact rfl
  refine ⟨⟨f,m,b⟩,rfl,fun t => (neg_lt_zero.mpr h.1.pos).asymm t.1.pos,rfl,fun s => ?_⟩
  exact (neg_lt_zero.mpr h.1.pos).asymm (positive_prefix (atomic_log h).1.pos s)

end Dissertation.Phase2.Paths
