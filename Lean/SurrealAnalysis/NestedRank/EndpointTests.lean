import SurrealAnalysis.NestedRank.UnitLevels
import SurrealAnalysis.NestedRank.Size

/-! Two tests of the proposed convention for the real middle block. -/
noncomputable section
universe u
namespace Dissertation.GeneralRank
open Dissertation.Selectors Dissertation.B045 Dissertation.B045.Scale Dissertation.B047
open Dissertation.B060 (length length_zero length_ordinal)
open Dissertation.B045.Address
open Dissertation.SurdReview (emb_unit)
open Ordinal

/-- If one tests only consecutive displayed supports and compares the
empty support vacuously, even the step permits arbitrary endpoints. -/
theorem empty_middle (x y : Surreal.{u}) :
    ∃ a b z w : Surreal.{u}, Dissertation.Selectors.Pure a ∧ Dissertation.Selectors.Pure b ∧
      Ordinary a b ∧ a ≠ b ∧ x = z + step a ∧ y = z + step b + w ∧
      Before z (step a) ∧ Before z (step b) ∧ Before (step b) w := by
  obtain ⟨pa,pb,cut,ne⟩ := inner_pair.{u}
  have ha : (0 : Surreal.{u}) < a := (onto _).choose.pos
  have hb : (0 : Surreal.{u}) < b := add_pos ha (onto _).choose.pos
  refine ⟨-a,-b,x,y-x,neg_pure pa,neg_pure pb,neg_cut cut,
    fun e => ne (neg_injective e),?_,?_,?_,?_,?_⟩
  all_goals simp [step,ha,hb,Before,empty_support]

/-- The ranks follow for every relation satisfying the prefix criterion
and containing the verified edge 1 → 2. -/
theorem first_ranks {R : Surreal.{u} → Surreal.{u} → Prop} (h : RespectsPrefixes R)
    (edge : R 1 2) {f : Surreal.{u} → Ordinal.{u}} (s : IsRank (Strict R) f) :
    f 1 = 0 ∧ f 2 = 1 := by
  have one : length (1 : Surreal.{u}) = 1 := by rw [← emb_unit,length_ordinal]
  have two : length (2 : Surreal.{u}) = Order.succ 1 := by
    have e := Dissertation.SurdReview.emb_succ (1 : Ordinal.{u})
    rw [emb_unit,one_add_one_eq_two] at e
    rw [← e,length_ordinal]
  have low : ∀ x, length x ≤ (1 : Ordinal.{u}) → f x = 0 := by
    intro x hx
    apply rank_zero s
    intro y r
    have l := (earlier h r).trans_le hx
    have e : length y = 0 := by
      apply le_antisymm _ (Ordinal.zero_le _)
      apply Order.lt_succ_iff.mp
      simpa [Order.succ_eq_add_one] using l
    have p : (word 0).Prefix (word x) := by
      refine ⟨by change length 0 ≤ length x; rw [length_zero]; exact Ordinal.zero_le _,?_⟩
      intro i hi
      change i < length 0 at hi
      rw [length_zero] at hi
      exact (hi.not_le (Ordinal.zero_le i)).elim
    exact r.1 (prefix_unique (h r) p (e.trans length_zero.symm))
  have z := low 1 one.le
  refine ⟨z,le_antisymm ((s 2 1).mpr ?_) ?_⟩
  · intro x r
    rw [low x (Order.lt_succ_iff.mp ((earlier h r).trans_eq two))]
    exact zero_lt_one
  · have l := descends s (x := 2) (y := 1)
      ⟨one_ne_zero,two_ne_zero,edge,one_lt_two.ne⟩
    rw [z] at l
    simpa only [Order.succ_eq_add_one,zero_add] using (Order.succ_le_iff.mpr l)

end Dissertation.GeneralRank
