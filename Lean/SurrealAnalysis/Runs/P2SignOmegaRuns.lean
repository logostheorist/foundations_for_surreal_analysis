import SurrealAnalysis.Pairs.P2SignPairsCompare
import SurrealAnalysis.Runs.P2SignPlus

/-! Compression of the individual sign lengths in Gonshor, Theorem
5.11(a). The positive run has length zero if it is empty, including at
a nonzero limit pair. Every minus in one pair has the same weight. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Omega
open Dissertation.B045 Dissertation.B045.Address
open Ordinal Order Pairs
variable {s t : Ordinal.{u}} (x : Surreal.{u})

def countBefore := (word x).rank (positiveSign x)
def weight (k : Ordinal.{u}) := omega0 ^ (countBefore x k + 1)
def total := ordinalSum (weight x)

theorem normal_total : IsNormal (total x) := by
  constructor
  · intro i
    rw [total,sum_succ]
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  · intro i h b
    rw [total,sum_limit _ _ h]
    exact ⟨fun le j l => (Ordinal.le_iSup (fun k : Set.Iio i =>
      ordinalSum (weight x) k) ⟨j,l⟩).trans le,fun f => Ordinal.iSup_le fun k => f k k.property⟩

private theorem limit_eq {p q : Ordinal.{u} → Ordinal.{u}} (hp : IsNormal p) (hq : IsNormal q)
    (l : t.IsLimit) (eq : ∀ i < t, i ≠ 0 → p i = q i) : p t = q t := by
  rw [hp.apply_of_isLimit l,hq.apply_of_isLimit l]
  apply le_antisymm
  · refine Ordinal.iSup_le fun j => ?_
    have g := l.succ_lt j.property
    exact (hp.strictMono (lt_succ j.val)).le.trans
      ((eq _ g (Ordinal.succ_ne_zero _)).trans_le
        (Ordinal.le_iSup (fun i : Set.Iio t => q i) ⟨_,g⟩))
  · refine Ordinal.iSup_le fun j => ?_
    have g := l.succ_lt j.property
    exact (hq.strictMono (lt_succ j.val)).le.trans
      ((eq _ g (Ordinal.succ_ne_zero _)).symm.trans_le
        (Ordinal.le_iSup (fun i : Set.Iio t => p i) ⟨_,g⟩))

theorem plus_run (h : s + t ≤ (word x).len)
    (f : ∀ k, s ≤ k → k < s + t → positiveSign x k) :
    total x (s+t) = total x s + if t = 0 then 0 else omega0 ^ (countBefore x s + t) := by
  induction t using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ i ih =>
    have hi : s + i < s + succ i := add_lt_add_left (lt_succ _) _
    have f' := fun k l r => f k l (lt_trans r hi)
    have e := ih (hi.le.trans h) f'
    have r : countBefore x (s+i) = countBefore x s + i := rank_run (hi.le.trans h) f'
    rw [if_neg (Ordinal.succ_ne_zero _),Ordinal.add_succ,
      show total x (succ (s+i)) = total x (s+i) + weight x (s+i) from sum_succ _ _,
      e,weight,r,← Ordinal.add_one_eq_succ,← add_assoc,add_assoc]
    congr 1
    exact add_omega0_opow (by
      split
      · exact opow_pos _ omega0_pos
      · exact (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_succ _))
  | H₃ i l ih =>
    rw [if_neg l.pos.ne']
    refine limit_eq ((normal_total x).trans (isNormal_add_right s))
      ((isNormal_add_right (total x s)).trans
        ((isNormal_opow one_lt_omega0).trans (isNormal_add_right (countBefore x s)))) l ?_
    intro j hj nz
    have le := add_le_add_left hj.le s
    simpa only [Function.comp_apply,if_neg nz] using
      ih j hj (le.trans h) (fun _ a b => f _ a (b.trans_le le))

theorem minus_run (h : s + t ≤ (word x).len)
    (f : ∀ k, s ≤ k → k < s + t → ¬positiveSign x k) :
    total x (s+t) = total x s + weight x s * t := by
  induction t using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ i ih =>
    have hi : s + i < s + succ i := add_lt_add_left (lt_succ _) _
    have f' := fun k l r => f k l (lt_trans r hi)
    have e := ih (hi.le.trans h) f'
    have r : countBefore x s = countBefore x (s+i) :=
      Word.rank_same (Ordinal.le_add_right _ _) (hi.le.trans h) f'
    rw [Ordinal.add_succ,
      show total x (succ (s+i)) = total x (s+i) + weight x (s+i) from sum_succ _ _,
      e,Ordinal.mul_succ,← add_assoc,weight,weight,← r]
  | H₃ i l ih =>
    refine limit_eq ((normal_total x).trans (isNormal_add_right s))
      ((isNormal_add_right (total x s)).trans
        (isNormal_mul_right (show 0 < weight x s from opow_pos _ omega0_pos))) l ?_
    intro j hj _
    have le := add_le_add_left hj.le s
    exact ih j hj (le.trans h) (fun _ a b => f _ a (b.trans_le le))

def plusWidth (i : Ordinal.{u}) := if alpha x i = 0 then 0 else omega0 ^ gamma x i
def minusWidth (i : Ordinal.{u}) := omega0 ^ (gamma x i + 1) * beta x i

theorem gamma_at_middle (i : Ordinal.{u}) : countBefore x (middle (word x) i) = gamma x i := by
  rw [middle_eq, gamma, sum_succ, ← plus_prefix]
  apply rank_run
  · rw [← middle_eq]; exact (mid_le_end _ _).trans (start_le _ _)
  · rw [← middle_eq]; exact fun _ l r => positive_run _ l r

theorem mid_total (i : Ordinal.{u}) :
    total x (middle (word x) i) = total x (start (word x) i) + plusWidth x i := by
  rw [middle_eq,plusWidth,gamma,sum_succ,← plus_prefix]
  apply plus_run
  · rw [← middle_eq]; exact (mid_le_end _ _).trans (start_le _ _)
  · rw [← middle_eq]; exact fun _ l r => positive_run _ l r

theorem end_total (i : Ordinal.{u}) :
    total x (start (word x) (succ i)) = total x (middle (word x) i) + minusWidth x i := by
  rw [end_eq,minusWidth,← gamma_at_middle]
  apply minus_run
  · rw [← end_eq]; exact start_le _ _
  · rw [← end_eq]
    intro k l r
    unfold positiveSign
    rw [negative_run _ l r]
    decide

theorem total_offsets (i : Ordinal.{u}) :
    total x (start (word x) i) = offsets (plusWidth x) (minusWidth x) i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp [total,offsets]
  | H₂ i ih => rw [end_total,mid_total,ih,offsets,sum_succ,add_assoc]
  | H₃ i l ih =>
    haveI : Nonempty (Set.Iio i) := ⟨⟨0,l.pos⟩⟩
    rw [start_limit _ l,(normal_total x).map_iSup,offsets,sum_limit _ _ l]
    exact iSup_congr fun j => ih j j.property

end Dissertation.Phase2.Signs.Omega
