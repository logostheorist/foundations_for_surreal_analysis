import SurrealAnalysis.BirthdayFields.P2SignInverse
import Mathlib.Algebra.Field.Subfield

/-! Epsilon trees as actual subfields. At the initial ordinal of a successor
cardinal this gives the entire tree with the prescribed birthday cardinal
bound and the finite linear-combination estimate. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B060 (length length_zero length_neg length_add_le)
open Dissertation.Phase2.Cuesta
open Ordinal _root_.Order Cardinal

variable {T : Ordinal.{u}} {K : Cardinal.{u}}

def epsilonField (ht : omega0 ^ T = T) : Subfield Surreal.{u} where
  carrier := prior T
  zero_mem' := by rw [mem_prior,length_zero]; exact (epsilon_limit ht).pos
  one_mem' := by rw [mem_prior,length_one]; exact (tower_one T).trans_eq (epsilon_tower ht)
  add_mem' := fun h g => (length_add_le _ _).trans_lt (Dissertation.B060.nadd_lt_omega_fixed ht h g)
  neg_mem' := by intro a h; rwa [mem_prior,length_neg]
  mul_mem' := fun h g => epsilon_mul ht h g
  inv_mem' := fun _ h => epsilon_inverse ht h

@[simp] theorem mem_epsilonField (ht : omega0 ^ T = T) (a : Surreal.{u}) :
    a ∈ epsilonField ht ↔ length a < T := Iff.rfl

theorem successor_height (h : ℵ₀ ≤ K) :
    omega0 ^ (succ K).ord = (succ K).ord := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  apply (opow_le_of_limit omega0_pos.ne' (isLimit_ord (h.trans (le_succ _)))).mpr
  intro a ha
  exact (Cardinal.card_le_iff.mp (card_omega_power h a (Cardinal.card_le_iff.mpr ha))).le

def cardinalField (h : ℵ₀ ≤ K) := epsilonField (successor_height h)

@[simp] theorem mem_cardinalField (h : ℵ₀ ≤ K) (a : Surreal.{u}) :
    a ∈ cardinalField h ↔ (length a).card ≤ K := Cardinal.card_le_iff.symm

theorem real_mem (h : ℵ₀ ≤ K) (r : ℝ) : real r ∈ cardinalField h := by
  rw [mem_cardinalField]
  exact (card_le_card (real_length _)).trans (card_omega0.trans_le h)

theorem linear_bound {ι : Type v} (s : Finset ι) (a : ι → Surreal.{u}) (r : ι → ℝ) :
    (length (∑ i ∈ s, real (r i) * a i)).card ≤
      (s.sup (fun i => length (a i))).card * ℵ₀ := by
  let t := s.sup (fun i => length (a i))
  have le (i) (hi : i ∈ s) : length (a i) ≤ t := Finset.le_sup (f := fun i => length (a i)) hi
  by_cases h : t = 0
  · have z : ∑ i ∈ s, real (r i) * a i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [length_eq_zero_iff.mp (((le i hi).trans_eq h).antisymm (Ordinal.zero_le _)),mul_zero]
    rw [z,length_zero,card_zero]
    exact Cardinal.zero_le _
  have p : ℵ₀ ≤ t.card * ℵ₀ := Cardinal.le_mul_left (mt card_eq_zero.mp h)
  apply (mem_cardinalField p _).mp
  refine (cardinalField p).sum_mem fun i hi =>
    (cardinalField p).mul_mem (real_mem p _) ((mem_cardinalField p _).mpr ?_)
  exact (card_le_card (le _ hi)).trans (Cardinal.le_mul_right aleph0_pos.ne')

theorem rational_bound {n : ℕ} (a : Fin n → Surreal.{u}) (r : Fin n → ℚ) :
    (length (∑ i, (r i : Surreal.{u}) * a i)).card ≤
      (Finset.univ.sup (fun i => length (a i))).card * ℵ₀ := by
  simpa only [map_ratCast] using linear_bound Finset.univ a (fun i => (r i : ℝ))

end Dissertation.Phase2.Signs.Facts
