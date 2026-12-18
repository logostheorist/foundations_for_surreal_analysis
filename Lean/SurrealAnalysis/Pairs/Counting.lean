import SurrealAnalysis.Pairs.Joins

/-! Counting selected days by ordinal enumeration. The rank at the
right endpoint agrees with the original subtype order type. -/
noncomputable section
universe u
namespace Dissertation.B045.Word
open Ordinal Order
variable {w : Word.{u}} {P Q : Ordinal.{u} → Prop} {i j k : Ordinal.{u}}

theorem rank_mono (w : Word.{u}) (P : Ordinal.{u} → Prop) :
    Monotone (w.rank P) := by
  intro a b l
  exact le_of_not_gt fun r => (not_lt_of_ge (l.trans (w.rank_ge _ _))) ((w.rank_iff _ _ _).mp r)

@[simp] theorem rank_zero (w : Word.{u}) (P : Ordinal.{u} → Prop) : w.rank P 0 = 0 :=
  le_antisymm (csInf_le' (show 0 ≤ w.atPos P 0 from Ordinal.zero_le _)) (Ordinal.zero_le _)

theorem rank_strict (h : P i) (l : i < j) : w.rank P i < w.rank P j :=
  (w.rank_iff _ _ _).mpr ((w.at_rank P (fun _ => h)).trans_lt l)

theorem rank_same (u : i ≤ j) (v : j ≤ w.len)
    (h : ∀ k, i ≤ k → k < j → ¬P k) : w.rank P i = w.rank P j := by
  refine (w.rank_mono _ u).antisymm (le_of_not_gt fun l => ?_)
  have t := (w.rank_iff _ _ _).mp l
  exact h _ (w.rank_ge _ _) t (w.member _ _ (t.trans_le v))

theorem rank_next (u : i < w.len) :
    w.rank P (succ i) = if @decide (P i) (Classical.propDecidable _) then
      succ (w.rank P i) else w.rank P i := by
  classical
  by_cases h : P i
  · simp [h]
    refine le_antisymm (le_of_not_gt ?_) (succ_le_of_lt (rank_strict h (lt_succ i)))
    intro l
    have t := lt_succ_iff.mp ((w.rank_iff _ _ _).mp l)
    exact (not_le_of_gt ((w.rank_ge _ _).trans_lt (w.increasing P (lt_succ _)))) t
  · simp [h]
    exact (rank_same (le_succ i) (succ_le_of_lt u) (fun _ l r =>
      (l.antisymm (lt_succ_iff.mp r)) ▸ h)).symm

theorem rank_count (w : Word.{u}) : w.rank w.marker w.len = w.count := by
  let ts : w.positions → Ordinal.{u} := fun p => w.rank w.marker (w.index p)
  have ht : StrictMono ts := fun p q l =>
    rank_strict p.property ((typein_lt_typein _).mpr l)
  have hl (p : w.positions) : ts p < w.rank w.marker w.len :=
    rank_strict p.property (typein_lt_self p.val)
  have hs (i) (hi : i < w.rank w.marker w.len) : ∃ p, ts p = i := by
    have l := (w.rank_iff _ _ _).mp hi
    obtain ⟨t,r⟩ := typein_surj (α := w.len.toType) (· < ·)
      (show w.atPos w.marker i < type (α := w.len.toType) (· < ·) by rw [type_toType]; exact l)
    have h := w.member _ _ l
    refine ⟨⟨t,by rw [r]; exact h⟩,?_⟩
    change w.rank w.marker (typein (α := w.len.toType) (· < ·) t) = i
    rw [r]
    exact (w.increasing _).injective (w.at_rank _ (fun _ => h))
  have eq (p : w.positions) : typein (α := w.positions) (· < ·) p = ts p := by
    induction p using (IsWellFounded.wf (α := w.positions) (r := (· < ·))).induction with
    | h p ih =>
      apply le_antisymm
      · apply le_of_not_gt
        intro l
        obtain ⟨q,s⟩ := typein_surj (α := w.positions) (· < ·)
          (l.trans (typein_lt_type _ _))
        have r := (typein_lt_typein (α := w.positions) (· < ·)).mp (s.trans_lt l)
        exact (ht r).ne ((ih q r).symm.trans s)
      · apply le_of_not_gt
        intro l
        obtain ⟨q,r⟩ := hs _ (l.trans (hl p))
        have t := ht.lt_iff_lt.mp (r.trans_lt l)
        exact ((typein_lt_typein (α := w.positions) (· < ·)).mpr t).ne ((ih _ t).trans r)
  refine le_antisymm (le_of_not_gt fun l => ?_) (le_of_not_gt fun l => ?_)
  · obtain ⟨p,r⟩ := hs _ l
    exact (typein_lt_type (α := w.positions) (· < ·) p).ne ((eq p).trans r)
  · obtain ⟨p,r⟩ := typein_surj (α := w.positions) (· < ·) l
    exact (hl p).ne ((eq p).symm.trans r)

end Dissertation.B045.Word
