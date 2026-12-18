import SurrealAnalysis.Uniformity.P2CompoundMinimal
import SurrealAnalysis.Fields.P2Arithmetic
import SurrealAnalysis.Trees.P2Order

/-! Minimal elements under pointwise simplicity. A strictly lower *function*
would have every value a prefix of the corresponding standard value. -/
noncomputable section
universe u

namespace Dissertation.Phase2.Compounds
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.SurdReview Dissertation.CutReview Dissertation.Phase2.Arithmetic
open Dissertation.B060 (length)

theorem agree {x y : Surreal.{u}} (h : x ≠ y → Prior x y)
    (e : length y ≤ length x) : x = y := by
  by_contra ne
  exact (prior_shorter (h ne)).not_le e

theorem add_minimal {g : Surreal.{u} → Surreal.{u} → Surreal.{u}} (inc : Increasing g)
    (rel : Relative (binary g) (binary (· + ·))) : g = (· + ·) := by
  funext x y
  induction x using Dissertation.Phase2.Order.wellFounded_prior.induction generalizing y with
  | h x ix =>
    induction y using Dissertation.Phase2.Order.wellFounded_prior.induction with
    | h y iy =>
      refine agree (rel ![x,y])
        ((sum_uniform (canonical_presents x) (canonical_presents y)).2 _ ⟨?_,?_⟩)
      · rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
        · exact (ix a ha.1 y).symm.trans_lt (inc.1 y ha.2)
        · exact (iy b hb.1).symm.trans_lt (inc.2 x hb.2)
      · rintro _ (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
        · exact (inc.1 y ha.2).trans_eq (ix a ha.1 y)
        · exact (inc.2 x hb.2).trans_eq (iy b hb.1)

theorem mul_minimal {g : Surreal.{u} → Surreal.{u} → Surreal.{u}} (rect : Rectangles g)
    (rel : Relative (binary g) (binary (· * ·))) : g = (· * ·) := by
  funext x y
  induction x using Dissertation.Phase2.Order.wellFounded_prior.induction generalizing y with
  | h x ix =>
    induction y using Dissertation.Phase2.Order.wellFounded_prior.induction with
    | h y iy =>
      have e (a b) (ha : Prior a x) (hb : Prior b y) :
          corner x y a b = g a y + g x b - g a b := by
        rw [ix a ha y,iy b hb,ix a ha b,corner]
      refine agree (rel ![x,y])
        ((product_uniform (canonical_presents x) (canonical_presents y)).2 _ ⟨?_,?_⟩)
      · rintro _ ⟨a,b,⟨ha,hb⟩ | ⟨ha,hb⟩,rfl⟩ <;> rw [e a b ha.1 hb.1,sub_lt_iff_lt_add]
        · exact rect ha.2 hb.2
        · rw [add_comm,add_comm (g x y)]
          exact rect ha.2 hb.2
      · rintro _ ⟨a,b,⟨ha,hb⟩ | ⟨ha,hb⟩,rfl⟩ <;> rw [e a b ha.1 hb.1,lt_sub_iff_add_lt]
        · rw [add_comm,add_comm (g a y)]
          exact rect ha.2 hb.2
        · exact rect ha.2 hb.2

theorem growth_pos {g : Surreal.{u} → Surreal.{u}} (gr : Growth g) (x : Surreal.{u}) :
    0 < g x := by
  simpa only [Nat.cast_zero,mul_zero] using gr (sub_lt_self x zero_lt_one) 0

theorem omega_minimal {g : Surreal.{u} → Surreal.{u}} (gr : Growth g)
    (rel : Relative g omegaMap) : g = omegaMap := by
  funext x
  induction x using Dissertation.Phase2.Order.wellFounded_prior.induction with
  | h x ih =>
    have pos := growth_pos gr x
    obtain ⟨d,hi,lo⟩ := Scale.exists_scale pos.ne'
    have b : Between (canonical x) (power d) := by
      constructor
      · intro a ha
        by_contra! bad
        have le := om_strict.monotone bad
        rw [scale_value,← ih a ha.1] at le
        obtain ⟨n,h⟩ := hi
        rw [abs_of_pos pos,abs_of_pos d.pos] at h
        exact (gr ha.2 n).not_le (h.trans (by
          rw [mul_comm (g a)]
          exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)))
      · intro a ha
        by_contra! bad
        have le := om_strict.monotone bad
        rw [scale_value,← ih a ha.1] at le
        obtain ⟨n,h⟩ := lo
        rw [abs_of_pos d.pos,abs_of_pos pos] at h
        exact (gr ha.2 n).not_le (le.trans (by rw [mul_comm (g x)]; exact h))
    have l : length (omegaMap x) ≤ length d.val := by
      rw [← scale_value d]
      by_cases eq : x = power d
      · rw [eq]
      · exact (prior_shorter (om_prior ⟨Dissertation.B025.canonical_interval.mp b,eq⟩)).le
    exact agree (rel x) (l.trans (d.first _ pos hi lo))

end Dissertation.Phase2.Compounds
