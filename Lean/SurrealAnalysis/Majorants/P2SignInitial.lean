import SurrealAnalysis.Runs.P2SignPlus
import SurrealAnalysis.Majorants.Equality

/-! The least ordinal majorant is the length of the first plus run. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal le_length)
open Ordinal _root_.Order Pairs

theorem below_ordinal_plus {x : Surreal.{u}} {i : Ordinal.{u}} (h : toSurreal i < x) :
    (word x).sym i = 2 := by
  have l := toSurreal.lt_iff_lt.mp (h.trans_le (le_length x))
  have p : Plus x i := ⟨_,h,length_ordinal i,le_rfl,h.le,fun y lo _ =>
    (length_ordinal i).trans_le (toSurreal.le_iff_le.mp (lo.trans (le_length y)))⟩
  rw [symbol,if_pos l,if_pos p]

theorem in_run {w : Word.{u}} {i k : Ordinal.{u}} (h : start w i ≤ k)
    (l : k < middle w i) : w.sym k = 2 := by
  rw [Word.sym,if_pos (l.trans_le ((mid_le_end w i).trans (start_le w _))),
    if_pos (positive_run w h l)]

theorem after_run (w : Word.{u}) (i : Ordinal.{u}) : w.sym (middle w i) ≠ 2 := by
  rw [Word.sym]
  split
  next h => rw [mid_minus w h]; decide
  decide

theorem initial_alpha (x : Surreal.{u}) : Dissertation.B049.alpha x = alpha x 0 := by
  rw [alpha,start_zero,sub_zero,Dissertation.SurdReview.cell]
  refine ⟨le_of_not_gt fun h => after_run _ _ (below_ordinal_plus h),?_⟩
  intro i hi
  have q (k) (h : k < middle (word x) 0) : (word x).sym k = 2 :=
    in_run (by rw [start_zero]; exact Ordinal.zero_le _) h
  apply Address.compare.mp
  refine ⟨i,fun k h => (below_ordinal_plus (toSurreal.strictMono h)).trans (q k (h.trans hi)).symm,?_⟩
  rw [q _ hi,Word.end_at (show (word (toSurreal i)).len = i from length_ordinal i)]
  decide

theorem initial_gamma (x : Surreal.{u}) : gamma x 0 = Dissertation.B049.alpha x := by
  rw [gamma,sum_succ,sum_zero,zero_add,initial_alpha]

theorem gamma_le_plusCount (x : Surreal.{u}) (i : Ordinal.{u}) :
    gamma x i ≤ plusCount x := by
  rw [gamma,← plus_prefix,← plus_total]
  exact Word.rank_mono _ _ (start_le _ _)

end Dissertation.Phase2.Signs
