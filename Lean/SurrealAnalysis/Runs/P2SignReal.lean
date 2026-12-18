import SurrealAnalysis.Runs.P2SignCardinals

/-! Real, dyadic and infinite lengths on the Conway quotient. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B045 Dissertation.B045.Scale Dissertation.B045.Address
open Dissertation.B047 (nu power onto)
open Dissertation.B060 (length length_ordinal length_zero le_length)
open Dissertation.SurdReview
open Dissertation.Phase2.Cuesta
open Dissertation.CutReview (om_zero infinite_value)
open Ordinal _root_.Order Cardinal
open scoped NaturalOps

variable {e : Scale.{u}} {a x : Surreal.{u}}

theorem one_small : length unitScale.{u}.val < omega0 ^ (1 : Ordinal.{u}) := by
  rw [unit_val,length_one,opow_one]
  exact one_lt_omega0

theorem real_length (r : ℝ) : length (real.{u} r) ≤ omega0 := by
  simpa only [unit_val,one_mul,opow_one] using real_multiple one_small.{u} r

theorem nondyadic_infinite (h : ¬dyadic (coeff x e)) : omega0 ≤ length x := by
  have he : e ∈ active x := e.nonzero_iff.mp (fun q => h (q.symm ▸ dyadic_zero))
  refine le_trans (omega0_le.mpr ?_) (e.strict.shorter x)
  intro n
  suffices r : (n : Ordinal.{u}) < length (e.strict.trunc x) from r.le
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact (Ordinal.zero_le _).trans_lt (grows he)
  | succ n ih =>
    obtain ⟨j,l,u,_⟩ := cofinal_marks he h ih
    rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
    exact (succ_le_iff.mpr l).trans_lt u

theorem real_finite_iff (r : ℝ) : length (real.{u} r) < omega0 ↔ dyadic r := by
  constructor
  · intro h
    by_contra n
    exact h.not_le (nondyadic_infinite (e := unitScale)
      (by rwa [real_coeff,unit_val,if_pos rfl]))
  rintro ⟨n,k,h⟩
  have q := dyadic_eq_grid unitScale.{u} h
  rw [unit_val,one_mul] at q
  rw [q]
  simpa only [opow_one] using int_small (part_small one_small.{u} n) k

theorem real_nondyadic (r : ℝ) : length (real.{u} r) = omega0 ↔ ¬dyadic r := by
  rw [← real_finite_iff.{u},not_lt]
  exact ⟨Eq.ge, fun h => (real_length r).antisymm h⟩

theorem nat_emb (n : ℕ) : toSurreal (n : Ordinal.{u}) = n := by
  induction n with
  | zero => rw [Nat.cast_zero,Dissertation.B049.emb_zero,Nat.cast_zero]
  | succ n ih => rw [Nat.cast_succ,Ordinal.add_one_eq_succ,emb_succ,ih,Nat.cast_succ]

theorem scale_infinite (h : a ≠ 0) : omega0 ≤ length (omegaMap a) := by
  rcases lt_or_gt_of_ne h with l|l
  · obtain ⟨d,rfl⟩ := onto a
    rw [scale_value]
    have lt : d.val < unitScale.val := by
      rw [← scale_value,unit_val,← om_zero]
      exact Dissertation.CutReview.om_strict l
    have p : (word unitScale.val).Prefix (word d.val) := by
      rw [unit_val]
      exact Dissertation.B025.simplest first_positive
        ⟨fun t ht => (show t = 0 from ht).symm ▸ d.pos,fun _ ht => False.elim ht⟩
    apply omega0_le.mpr
    intro n
    refine le_trans ?_ (part_prefix p d.pos (smaller lt) n).1
    change (n : Ordinal) ≤ length (unitScale.{u}.part n)
    induction n with
    | zero => rw [Nat.cast_zero]; exact Ordinal.zero_le _
    | succ n ih =>
      rw [Nat.cast_succ,Ordinal.add_one_eq_succ]
      refine succ_le_iff.mpr (ih.trans_lt (lt_of_le_of_ne (half_prefix _ _).1 ?_))
      intro v
      have q := prefix_unique (half_prefix _ _) (extends_refl _) v
      linarith only [q,unitScale.{u}.double_part n,unitScale.{u}.part_pos (n+1)]
  apply omega0_le.mpr
  intro n
  apply toSurreal.le_iff_le.mp
  rw [nat_emb]
  exact (infinite_value l n).le.trans (le_length _)

theorem coefficient_card (h : a ≠ 0) (r : ℝ) (hr : r ≠ 0) :
    (length (omegaMap a * real r)).card = (length (omegaMap a)).card := by
  have c := card_le_card (scale_infinite h)
  rw [card_omega0] at c
  obtain ⟨d,rfl⟩ := onto a
  rw [scale_value] at c ⊢
  refine (real_card_le c le_rfl _).antisymm (card_le_card ?_)
  rw [← pure_eq,← pure_term]
  have active : d ∈ active (NormalForm.pure d r) := d.nonzero_iff.mp (by
    rwa [NormalForm.pure_coeff,if_pos rfl])
  simpa only [scale_value] using scale_term active

theorem finite_iff_dyadic (x : Surreal.{u}) :
    length x < omega0 ↔ ∃ r : ℝ, dyadic r ∧ x = real r := by
  constructor
  · intro h
    have only : ∀ e ∈ active x, e.val = 1 := by
      intro d hd
      have p : power d = 0 := by
        by_contra n
        exact h.not_le ((scale_infinite n).trans (scale_shorter hd))
      rw [← scale_value,p,om_zero]
    have eq : x = real (coeff x unitScale) := by
      apply coeff_injective
      funext d
      rw [real_coeff]
      split
      next s => rw [ext_val (s.symm.trans unit_val.symm)]
      next s => exact not_ne_iff.mp (fun t => s (only d (d.nonzero_iff.mp t)).symm)
    exact ⟨_,(real_finite_iff.{u} _).mp (eq ▸ h),eq⟩
  rintro ⟨r,p,eq⟩
  exact eq.symm ▸ (real_finite_iff.{u} r).mpr p

theorem non_dyadic_omega_card (h : ¬ ∃ r : ℝ, dyadic r ∧ x = real r) :
    (length (omegaMap x)).card = (length x).card :=
  omega_card x (le_of_not_gt (mt (finite_iff_dyadic x).mp h))

end Dissertation.Phase2.Signs.Facts
