import SurrealAnalysis.Runs.P2SignOmegaGrouped
import SurrealAnalysis.Runs.P2SignOmegaLimit

/-! Theorem 20. Fold the initial plus into the first pair only.
The regrouping is independent of the cited individual sign rule. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Omega
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.SurdReview (omegaMap)
open Ordinal Order

variable (x : Surreal.{u})

def correctedPlus (i : Ordinal.{u}) :=
  if i = 0 ∨ alpha x i ≠ 0 then omega0 ^ gamma x i else 0

private theorem initial : correctedPlus x 0 = 1 + plusWidth x 0 := by
  simp only [correctedPlus, true_or, if_true, plusWidth, gamma, sum_succ, sum_zero, zero_add]
  split
  next h => simp [h]
  next h =>
    apply Eq.symm
    apply add_omega0_opow
    simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr (Ordinal.pos_iff_ne_zero.mpr h)

private abbrev old := offsets (plusWidth x) (minusWidth x)
private abbrev newOff := offsets (correctedPlus x) (minusWidth x)

private theorem shift (i : Ordinal.{u}) (p : 0 < i) :
    newOff x i = 1 + old x i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => exact (lt_irrefl _ p).elim
  | H₂ i ih =>
    unfold newOff old offsets at *
    rw [sum_succ,sum_succ]
    rcases eq_or_ne i 0 with rfl|h
    · simp [initial,add_assoc]
    rw [ih (Ordinal.pos_iff_ne_zero.mpr h),add_assoc]
    simp [correctedPlus,plusWidth,h,ite_not]
  | H₃ i l ih =>
    haveI : Nonempty (Set.Iio i) := ⟨⟨0,l.pos⟩⟩
    unfold newOff old offsets
    rw [sum_limit _ _ l,sum_limit _ _ l,(isNormal_add_right 1).map_iSup]
    change (⨆ j : Set.Iio i, newOff x j) = ⨆ j : Set.Iio i, 1 + old x j
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro j
      refine le_trans ?_ (Ordinal.le_iSup (fun k : Set.Iio i => 1 + old x k) j)
      rcases eq_or_ne j.val 0 with e|e
      · simp [e,newOff,offsets]
      exact (ih j j.property (Ordinal.pos_iff_ne_zero.mpr e)).le
    apply Ordinal.iSup_le
    intro j
    refine le_trans ?_ (Ordinal.le_iSup (fun k : Set.Iio i => newOff x k)
      ⟨_,l.succ_lt j.property⟩)
    change 1 + old x j ≤ newOff x (succ j.val)
    rw [ih _ (l.succ_lt j.property) (succ_pos _)]
    exact add_le_add_left (sum_mono _ (le_succ _)) _

def corrected := joinPairs (correctedPlus x) (minusWidth x) (phi x)

theorem folded (hx : x ≠ 0) : grouped x = corrected x := by
  have p : 0 < phi x := by
    apply Ordinal.pos_iff_ne_zero.mpr
    intro h
    apply hx
    rw [← length_eq_zero_iff,length_sum,h,sum_zero]
  have e : length (grouped x) = length (corrected x) := by
    rw [grouped,length_concat,single_length,tail,corrected,length_joinPairs,length_joinPairs]
    exact (shift x _ p).symm
  refine prefix_unique ⟨e.le,?_⟩ (extends_refl _) e
  intro k hk
  have t : k < newOff x (phi x) := hk.trans_eq (e.trans (length_joinPairs _ _ _))
  rcases eq_or_ne k 0 with rfl|h
  · rw [first_plus,eq_comm,corrected,read_joinPairs t]
    exact ⟨0,p,by simp [offsets],by simpa [offsets,correctedPlus] using (opow_pos (gamma x 0) omega0_pos)⟩
  obtain ⟨d,rfl⟩ : ∃ d, k = 1 + d :=
    ⟨_,(Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr (Ordinal.pos_iff_ne_zero.mpr h))).symm⟩
  change 1 + d < length (grouped x) at hk
  rw [grouped,length_concat,single_length] at hk
  have hd := (add_lt_add_iff_left 1).mp hk
  have r := concat_right (child 0 true) (tail x) d hd
  rw [single_length] at r
  rw [grouped,r,tail,corrected,Bool.eq_iff_iff,read_joinPairs
    (hd.trans_eq (length_joinPairs _ _ _)),read_joinPairs t]
  apply exists_congr
  intro i
  rcases eq_or_ne i 0 with rfl|hi
  · simp [offsets,initial,add_lt_add_iff_left]
  have a : correctedPlus x i = plusWidth x i := by simp [correctedPlus,plusWidth,hi,ite_not]
  have b := shift x i (Ordinal.pos_iff_ne_zero.mpr hi)
  unfold newOff old at b
  rw [b,a,add_assoc,add_le_add_iff_left,
    add_lt_add_iff_left]

theorem omega_pairs_zero :
    phi (0 : Surreal.{u}) = 0 ∧
    omegaMap (0 : Surreal.{u}) = joinPairs (fun _ => 1) (fun _ => 0) 1 := by
  refine ⟨phi_zero,?_⟩
  have e : length (omegaMap (0 : Surreal.{u})) = 1 := by
    rw [Dissertation.CutReview.om_zero,← Dissertation.SurdReview.emb_unit,
      Dissertation.B060.length_ordinal]
  have f : offsets (fun _ : Ordinal.{u} => 1) (fun _ => 0) 1 = 1 := by
    rw [offsets,← succ_zero, sum_succ]
    simp
  have g := e.trans (f.symm.trans (length_joinPairs _ _ _).symm)
  refine prefix_unique ⟨g.le,?_⟩ (extends_refl _) g
  intro i hi
  have h := hi.trans_eq e
  rw [Ordinal.lt_one_iff_zero.mp h,omega_grouped_zero,first_plus,eq_comm,
    read_joinPairs (zero_lt_one.trans_eq f.symm)]
  exact ⟨0,zero_lt_one,by simp [offsets],by simp [offsets]⟩

theorem omega_pairs (hx : x ≠ 0) (rule : Individual x (omegaMap x)) :
    omegaMap x = corrected x := (omega_grouped x rule).trans (folded x hx)

/-- For a nonempty input the new display has exactly the strength of
Gonshor's individual rule, including at limit pairs. -/
theorem pairs_iff (hx : x ≠ 0) :
    omegaMap x = corrected x ↔ Individual x (omegaMap x) := by
  rw [individual_iff,folded x hx]

open OmegaLimit

theorem limit_test : correctedPlus extended.{u} omega0 = 0 ∧
    0 < minusWidth extended.{u} omega0 := by
  have h := (pair_active extended (i := omega0.{u})).mp
    ((lt_succ _).trans_eq count_extended.symm)
  refine ⟨by simp [correctedPlus,omega0_pos.ne',empty_plus_at_limit],?_⟩
  exact mul_pos (opow_pos _ omega0_pos)
    (Ordinal.pos_iff_ne_zero.mpr (h.resolve_left (not_not.mpr empty_plus_at_limit)))

end Dissertation.Phase2.Signs.Omega
