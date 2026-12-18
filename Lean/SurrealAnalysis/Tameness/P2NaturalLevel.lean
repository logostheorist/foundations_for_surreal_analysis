import SurrealAnalysis.Tameness.P2LevelTests
import SurrealAnalysis.Transfer.P2WitnessNaturals

/-! Proposition S4. Check the displayed sides independently of the
alternative grid presentation, then use the actual bounded level. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open Dissertation.SurdReview Dissertation.B060 Dissertation.Selectors
open LevelTests Ordinal
open scoped Dissertation.Phase2.Cuesta Classical

def squares (x : Surreal.{u}) : Sides.{u} :=
  ⟨{y | ∃ n : ℕ, y = -((x-n)^2)},∅⟩

theorem square_cut (x : Surreal.{u}) : Presents (squares x) (P x) := by
  by_cases h : ∃ n : ℕ, x = n
  · rw [show P x = 1 from (mark_iff x).mpr h]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,?_⟩
    · rintro _ ⟨n,rfl⟩
      exact (neg_nonpos.mpr (sq_nonneg _)).trans_lt zero_lt_one
    intro y hy
    obtain ⟨n,rfl⟩ := h
    have t := above_presents (0 : Surreal.{u})
    rw [above_small le_rfl zero_lt_one] at t
    exact t.2 y ⟨fun a e => (show a = (0 : Surreal.{u}) from e).trans_lt
      (hy.1 0 ⟨n,by simp⟩),fun _ e => False.elim e⟩
  rw [P,B064.mark,if_neg h]
  refine ⟨⟨?_,fun _ e => False.elim e⟩,fun y _ => ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun e => h ⟨n,e⟩)))
  rw [length_zero]
  exact Ordinal.zero_le _

theorem natural_level :
    LevelTests.level P.{u} (-1) (toSurreal omega0) 1 true = Set.range (Nat.cast : ℕ → Surreal.{u}) := by
  ext x
  constructor
  · intro t
    by_contra h
    have k : ¬ ∃ n : ℕ, x = n := fun ⟨n,e⟩ => h ⟨n,e.symm⟩
    have a : 1 ≤ P x := t.2.2
    rw [P,B064.mark,if_neg k] at a
    exact one_pos.not_le a
  rintro ⟨n,rfl⟩
  have a : P (n : Surreal.{u}) = 1 := (mark_iff _).mpr ⟨n,rfl⟩
  exact ⟨(neg_lt_zero.mpr zero_lt_one).trans_le (Nat.cast_nonneg _),
    no_mark_above_omega a,a.ge⟩

theorem fails : ¬ SupProperty (fun _ : Unit => P.{u}) := by
  intro test
  have z : P (0 : Surreal.{u}) = 1 := (mark_iff _).mpr ⟨0,by simp⟩
  have k := test () (-1) _ ((neg_lt_zero.mpr zero_lt_one).trans (no_mark_above_omega z)) 1 true
  rw [natural_level] at k
  rcases k with e|⟨⟨s,b⟩,_⟩
  · exact (Set.range_nonempty _).ne_empty e
  apply (sub_lt_self s zero_lt_one).not_le
  apply b.2
  rintro _ ⟨n,rfl⟩
  exact le_sub_iff_add_le.mpr (b.1 ⟨n+1,Nat.cast_succ n⟩)

end Dissertation.Phase2.Witness.Naturals
