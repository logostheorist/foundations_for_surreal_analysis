import SurrealAnalysis.BirthdayFields.P2SignSubfields

/-! Ordinal and cardinal bounds in Fact 4(12–13). The root construction
itself is cited separately. No regularity is assumed of the strict cutoff. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Ordinal _root_.Order Cardinal
open Dissertation.B060 (length)
open Dissertation.Phase2.Cuesta
variable {K : Cardinal.{u}} {a : Ordinal.{u}}

def above (a : Ordinal.{u}) := nfp (fun t => omega0 ^ t) (succ a)

theorem least_above (a : Ordinal.{u}) :
    IsLeast {t | a < t ∧ omega0 ^ t = t} (above a) := by
  have n := isNormal_opow (one_lt_omega0.{u})
  exact ⟨⟨(lt_succ a).trans_le (le_nfp _ _), n.nfp_fp _⟩,
    fun _ h => nfp_le_fp n.monotone (succ_le_iff.mpr h.1) h.2.le⟩

theorem above_card (inf : ℵ₀ ≤ a.card) : (above a).card = a.card := by
  refine le_antisymm ?_ (card_le_card (least_above a).1.1.le)
  let t := fun n : ℕ => (fun x : Ordinal.{u} => omega0 ^ x)^[n] (succ a)
  have small (n : ℕ) : (t n).card ≤ a.card := by
    induction n with
    | zero => exact succ_small inf le_rfl
    | succ n ih =>
      unfold t
      rw [Function.iterate_succ_apply']
      exact card_omega_power inf _ ih
  apply Cardinal.card_le_iff.mpr
  have size : #(ULift.{u} ℕ) < succ a.card := by
    rw [mk_uLift, mk_nat, lift_aleph0]
    exact lt_succ_iff.mpr inf
  have b := iSup_lt_ord_of_isRegular (f := fun i : ULift.{u} ℕ => t i.down)
    (isRegular_succ inf) size (fun i => Cardinal.card_le_iff.mp (small i.down))
  refine lt_of_le_of_lt ?_ b
  unfold above
  rw [← iSup_iterate_eq_nfp]
  exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun i : ULift.{u} ℕ => t i.down) ⟨n⟩

theorem combinations (a : Ordinal.{u}) {n : ℕ} (x : Fin n → Surreal.{u})
    (r : Fin n → ℚ) (h : ∀ i, length (x i) ≤ a) :
    length (∑ i, (r i : Surreal.{u}) * x i) < above a := by
  let F := epsilonField (least_above a).1.2
  change (∑ i, (r i : Surreal.{u}) * x i) ∈ F
  have rational (q : ℚ) : (q : Surreal.{u}) ∈ F := by
    rw [← map_ratCast F.subtype q]
    exact (q : F).property
  exact F.sum_mem fun i _ => F.mul_mem (rational _) ((h i).trans_lt (least_above a).1.1)

/-- Countable birthdays include every countable ordinal, up to but
excluding the initial ordinal of the first uncountable cardinal. -/
theorem countable_birthday (x : Surreal.{u}) :
    (length x).card ≤ ℵ₀ ↔ length x < (ℵ₁ : Cardinal.{u}).ord := by
  rw [← succ_aleph0]
  exact Cardinal.card_le_iff

theorem strict_height (h : ℵ₀ < K) : omega0 ^ K.ord = K.ord := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  apply (opow_le_of_limit omega0_pos.ne' (isLimit_ord h.le)).mpr
  intro b hb
  exact (Cardinal.lt_ord.mpr ((card_omega_power (le_max_left ℵ₀ b.card) b
    (le_max_right _ _)).trans_lt (max_lt h (Cardinal.lt_ord.mp hb)))).le

def strictField (h : ℵ₀ < K) := epsilonField (strict_height h)

theorem mem_strict (h : ℵ₀ < K) (x : Surreal.{u}) :
    x ∈ strictField h ↔ (length x).card < K := Cardinal.lt_ord

theorem common_bound (h : ℵ₀ < K) {ι : Type} (s : Finset ι) (x : ι → Surreal.{u})
    (m : ∀ i ∈ s, x i ∈ strictField h) :
    ∃ L < K, ∃ inf : ℵ₀ ≤ L, ∀ i ∈ s, x i ∈ cardinalField inf := by
  let f := fun i => (length (x i)).card
  have b : s.sup f < K := (Finset.sup_lt_iff ((Cardinal.zero_le _).trans_lt h)).mpr
    fun i hi => (mem_strict h _).mp (m i hi)
  exact ⟨_,max_lt h b,le_max_left _ _,fun i hi =>
    (mem_cardinalField _ _).mpr ((Finset.le_sup (f := f) hi).trans (le_max_right _ _))⟩

end Dissertation.Phase2.Signs.Facts
