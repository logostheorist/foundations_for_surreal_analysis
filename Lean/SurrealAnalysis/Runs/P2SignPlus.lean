import SurrealAnalysis.Trees.P2SignPairsSum
import SurrealAnalysis.Pairs.Counting

/-! Counting the plus signs, including at a limit of pairs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Ordinal Order Pairs

private theorem rank_sup (w : Word.{u}) (P : Ordinal.{u} → Prop) {ι : Type (u+1)}
    [Small.{u} ι] (f : ι → Ordinal.{u}) :
    w.rank P (⨆ i, f i) = ⨆ i, w.rank P (f i) := by
  apply le_antisymm
  · apply le_of_not_gt
    intro g
    obtain ⟨i,hi⟩ := Ordinal.lt_iSup.mp ((w.rank_iff _ _ _).mp g)
    exact ((w.rank_iff _ _ _).mpr hi).not_le (Ordinal.le_iSup (fun i => w.rank P (f i)) i)
  exact Ordinal.iSup_le fun i => w.rank_mono P (Ordinal.le_iSup f i)

theorem rank_run {w : Word.{u}} {P : Ordinal.{u} → Prop} {s t : Ordinal.{u}}
    (h : s + t ≤ w.len) (f : ∀ k, s ≤ k → k < s + t → P k) :
    w.rank P (s + t) = w.rank P s + t := by
  induction t using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ i ih =>
    classical
    have hi : s + i < s + succ i := add_lt_add_left (lt_succ _) _
    have p := f _ (Ordinal.le_add_right _ _) hi
    have e := ih (hi.le.trans h) (fun _ l r => f _ l (r.trans hi))
    rw [Ordinal.add_succ,Word.rank_next (hi.trans_le h),if_pos (decide_eq_true p),e,Ordinal.add_succ]
  | H₃ i l ih =>
    rw [(isNormal_add_right s).apply_of_isLimit l,rank_sup,
      (isNormal_add_right (w.rank P s)).apply_of_isLimit l]
    apply iSup_congr
    intro j
    have le := add_le_add_left (show j.val ≤ i from j.property.le) s
    exact ih j j.property (le.trans h) (fun _ a b => f _ a (b.trans_le le))

variable (x : Surreal.{u})

def positiveSign (k : Ordinal.{u}) := (word x).plus k = true

/-- Cumulative plus count in a prefix ending at a pair boundary. -/
theorem plus_prefix (i : Ordinal.{u}) :
    (word x).rank (positiveSign x) (start (word x) i) = ordinalSum (alpha x) i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ i ih =>
    have e : (word x).rank (positiveSign x) (middle (word x) i) =
        (word x).rank (positiveSign x) (start (word x) (succ i)) := by
      apply Word.rank_same (mid_le_end _ _) (start_le _ _)
      intro k l r
      unfold positiveSign
      rw [negative_run _ l r]
      decide
    rw [← e,middle_eq,sum_succ,← ih]
    apply rank_run
    · rw [← middle_eq]; exact (mid_le_end _ _).trans (start_le _ _)
    · rw [← middle_eq]
      exact fun _ l r => positive_run _ l r
  | H₃ i hi ih =>
    rw [start_limit _ hi,rank_sup,sum_limit _ _ hi]
    exact iSup_congr fun j => ih j j.property

def plusCount := ordinalSum (alpha x) (phi x)

theorem plus_total :
    (word x).rank (positiveSign x) (length x) = plusCount x := by
  have h := plus_prefix x (phi x)
  rw [phi,← size_eq_count,start_size,size_eq_count] at h
  exact h

/-- The actual plus positions in increasing order have the sum as order type. -/
def plusIso : Set.Iio (plusCount x) ≃o {j : Ordinal.{u} // j < length x ∧ positiveSign x j} where
  toFun i :=
    let h := ((word x).rank_iff (positiveSign x) (length x) i).mp
      (i.property.trans_eq (plus_total x).symm)
    ⟨_,h,(word x).member _ _ h⟩
  invFun j := ⟨(word x).rank (positiveSign x) j.val,
    (Word.rank_strict j.property.2 j.property.1).trans_eq (plus_total x)⟩
  left_inv i := by
    apply Subtype.ext
    apply ((word x).increasing (positiveSign x)).injective
    exact (word x).at_rank _ (fun _ => (word x).member _ _
      (((word x).rank_iff (positiveSign x) (length x) i).mp
        (i.property.trans_eq (plus_total x).symm)))
  right_inv j := Subtype.ext ((word x).at_rank _ (fun _ => j.property.2))
  map_rel_iff' := by
    intro i j
    exact ((word x).increasing (positiveSign x)).le_iff_le

end Dissertation.Phase2.Signs
