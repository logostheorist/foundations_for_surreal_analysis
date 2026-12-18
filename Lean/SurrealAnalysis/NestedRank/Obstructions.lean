import SurrealAnalysis.NestedRank.Foundation
import SurrealAnalysis.Nested.ProperTruncation

/-! A fragment of level one sufficient to test well-foundedness.
The two outer blocks are empty, the real multiplier is 1, 2 or 1/2,
and even the inner ordinary truncation is required to be proper. -/
noncomputable section
universe u
namespace Dissertation.GeneralRank
open Dissertation.Selectors Dissertation.B045 Dissertation.B045.Scale Dissertation.B047
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.CutReview
open scoped Classical

def Edge (g : Surreal.{u} → Surreal.{u}) (x y : Surreal.{u}) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧
  ∃ a b r : Surreal.{u}, Pure a ∧ Pure b ∧ Ordinary a b ∧ a ≠ b ∧
    (r = 1 ∨ r = 2 ∨ r = Surreal.powHalf 1) ∧ 0 < r ∧
    x = 0 + 1 * g a ∧ y = 0 + r * g b + 0 ∧
    Before 0 (1 * g a) ∧ Before 0 (r * g b) ∧ Before (r * g b) 0

theorem self_one : Ordinary (1 : Surreal.{u}) 1 := by
  obtain ⟨c,h⟩ := onto (-1 : Surreal.{u})
  refine ⟨c,fun d => ?_⟩
  by_cases l : c.val < d.val
  · rw [if_pos l]
  rw [if_neg l,← om_zero,mono_coeff,if_neg]
  intro e
  apply l
  rw [← power_lt,h,← e]
  exact neg_lt_zero.mpr zero_lt_one

theorem reflexive_failure {R : Surreal.{u} → Surreal.{u} → Prop}
    (incl : ∀ x, x ≠ 0 → Ordinary x x → R x x)
    (f : Surreal.{u} → Ordinal.{u}) : ¬ IsRank R f :=
  no_self (incl 1 one_ne_zero self_one) f

theorem neg_coeff (x : Surreal.{u}) (d : Scale.{u}) : coeff (-x) d = -coeff x d := by
  have h := congrFun (coeff_add x (-x)) d
  have z : coeff (0 : Surreal.{u}) d = 0 := by
    by_contra ne
    have m := d.nonzero_iff.mp ne
    rw [empty_support] at m
    exact m.elim
  rw [add_neg_cancel,z,Pi.add_apply] at h
  exact neg_eq_of_add_eq_zero_right h.symm |>.symm

theorem neg_pure {x : Surreal.{u}} (p : Pure x) : Pure (-x) := by
  refine ⟨neg_ne_zero.mpr p.1,fun d hd => p.2 d ?_⟩
  rw [← nonzero_iff,neg_coeff,neg_ne_zero] at hd
  exact d.nonzero_iff.mp hd

theorem neg_cut {x y : Surreal.{u}} (p : Ordinary x y) : Ordinary (-x) (-y) := by
  obtain ⟨c,h⟩ := p
  refine ⟨c,fun d => ?_⟩
  rw [neg_coeff,neg_coeff,h]
  split <;> simp

def twoValues (x : Surreal.{u}) := 1 + step x

theorem twoValues_admitted : Admitted (fun x : Inputs.{u} 1 => twoValues (x 0)) := by
  obtain ⟨p⟩ := step_admitted.{u}
  exact ⟨.add (.literal 1) p⟩

theorem cycle : Edge twoValues.{u} 1 2 ∧ Edge twoValues.{u} 2 1 := by
  obtain ⟨pa,pb,cut,ne⟩ := inner_pair.{u}
  have ha : (0 : Surreal.{u}) < a := (onto _).choose.pos
  have hb : (0 : Surreal.{u}) < b := add_pos ha (onto _).choose.pos
  have half := Surreal.double_powHalf_succ_eq_powHalf.{u} 0
  rw [Surreal.powHalf_zero] at half
  change 2 * Surreal.powHalf.{u} 1 = 1 at half
  constructor
  · refine ⟨one_ne_zero,two_ne_zero,one_lt_two.ne,-a,-b,2,neg_pure pa,neg_pure pb,
      neg_cut cut,fun e => ne (neg_injective e),.inr (.inl rfl),zero_lt_two,?_,?_,?_,?_,?_⟩
    all_goals simp [twoValues,step,ha,hb,Before,empty_support]
  · refine ⟨two_ne_zero,one_ne_zero,one_lt_two.ne',a,b,Surreal.powHalf 1,pa,pb,cut,ne,
      .inr (.inr rfl),by linarith,?_,?_,?_,?_,?_⟩
    · simp [twoValues,step,not_lt.mpr ha.le,one_add_one_eq_two]
    · simp only [twoValues,step,if_neg (not_lt.mpr hb.le),one_add_one_eq_two,zero_add,add_zero]
      exact (mul_comm _ _ |>.trans half).symm
    all_goals simp [Before,empty_support]

theorem cycle_failure {R : Surreal.{u} → Surreal.{u} → Prop}
    (incl : ∀ x y, Edge twoValues x y → R x y) :
    ¬ WellFounded R ∧ ¬ ∃ f : Surreal.{u} → Ordinal.{u}, IsRank R f := by
  have bad : ¬ WellFounded R := fun h =>
    h.asymmetric _ _ (incl _ _ cycle.1) (incl _ _ cycle.2)
  exact ⟨bad,fun ⟨_,r⟩ => bad (rank_wf r)⟩

theorem step_recheck : Edge step.{u} 1 2 ∧ Edge sign.{u} 1 2 ∧
    ¬ Ordinary (1 : Surreal.{u}) 2 := by
  have incl : ∀ g : Surreal.{u} → Surreal.{u}, LevelOneTwo g 1 2 → Edge g 1 2 := by
    rintro g ⟨x,y,pa,pb,cut,ne,rest⟩
    exact ⟨x,y,one_lt_two.ne,a,b,2,pa,pb,cut,ne,.inr (.inl rfl),zero_lt_two,rest⟩
  exact ⟨incl _ step_and_sign.1,incl _ step_and_sign.2.1,step_and_sign.2.2.1⟩

end Dissertation.GeneralRank
