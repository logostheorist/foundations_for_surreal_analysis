import SurrealAnalysis.Runs.P2FirstDeletion

/-! Deleting minuses cannot delay any plus. Compare weights at the same
index for the reverse inequality, and along the embedding for the forward
inequality. This works without a last deleted position. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Deletion
open Ordinal _root_.Order Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.SurdReview (omegaMap)
open Omega Stretch

variable (b a : Surreal.{u})

theorem plus_kept {i : Ordinal.{u}} (l : i < length b) (p : positiveSign b i) :
    retain b a i := by
  intro h
  unfold positiveSign at p
  have m := h.1
  rw [Word.sym,if_pos (show i < (word b).len from l),if_pos p] at m
  contradiction

theorem earlier_plus {i : Ordinal.{u}} (l : i < length b) (p : positiveSign b i) :
    ∃ j ≤ i, j < length (first b a) ∧ positiveSign (first b a) j := by
  let j := (word b).rank (retain b a) i
  have e : (word b).atPos (retain b a) j = i :=
    (word b).at_rank _ (fun _ => plus_kept b a l p)
  have g : j < length (first b a) := ((word b).rank_iff (retain b a) (length b) j).mpr
    (e.trans_lt l) |>.trans_eq (show length (first b a) = (word b).rank (retain b a) (length b)
      from length_realize _).symm
  refine ⟨j,((word b).increasing (retain b a)).id_le j |>.trans_eq e,g,?_⟩
  rw [positiveSign,(subword b a).read j g,e]
  exact p

theorem prefix_count (i : Ordinal.{u}) (l : i ≤ length b) :
    countBefore b i ≤ countBefore (first b a) i := by
  let r := (word b).rank (retain b a)
  have aux (t : Ordinal.{u}) (ht : t ≤ length b) :
      countBefore b t ≤ countBefore (first b a) (r t) := by
    induction t using Ordinal.lt_wf.induction with
    | h t ih =>
      apply le_of_not_gt
      intro bad
      let k := (word b).atPos (positiveSign b) (countBefore (first b a) (r t))
      have lt : k < t := ((word b).rank_iff _ _ _).mp bad
      have inside := lt.trans_le ht
      have p : positiveSign b k := (word b).member _ _ inside
      have g : r k < r t := Word.rank_strict (plus_kept b a inside p) lt
      have m : r k < length (first b a) := by
        have e : length (first b a) = r (length b) := length_realize _
        exact g.trans_le (((word b).rank_mono _ ht).trans_eq e.symm)
      have q : positiveSign (first b a) (r k) := by
        rw [positiveSign,(subword b a).read _ m,(word b).at_rank _ (fun _ => plus_kept b a inside p)]
        exact p
      have w : countBefore (first b a) (r t) ≤ countBefore b k := by
        apply le_of_not_gt
        intro u
        exact ((word b).increasing (positiveSign b) u).not_le ((word b).rank_ge _ k)
      exact ((ih k lt inside.le).trans_lt (Word.rank_strict (w := word (first b a)) q g)).not_le w
  have e : r i ≤ i := le_of_not_gt fun h =>
    (((word b).rank_iff _ _ _).mp h).not_le (((word b).increasing _).id_le _)
  exact (aux i l).trans ((word (first b a)).rank_mono _ e)

theorem prefix_weight (i : Ordinal.{u}) (l : i ≤ length b) :
    total b i ≤ total (first b a) i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp [total]
  | H₂ i ih =>
    rw [total,total,sum_succ,sum_succ]
    have h := (le_succ _).trans l
    exact add_le_add (ih h)
      (opow_le_opow_right omega0_pos (add_le_add_right (prefix_count b a i h) _))
  | H₃ i lim ih =>
    rw [total,total,sum_limit _ _ lim,sum_limit _ _ lim]
    exact Ordinal.iSup_le fun j => (ih j j.property (j.property.le.trans l)).trans
      (Ordinal.le_iSup (fun k : Set.Iio i => total (first b a) k) j)

theorem equality (base : BaseRule.{u}) (same : length (first b a) = length b) :
    length (omegaMap (first b a)) = length (omegaMap b) := by
  refine le_antisymm (first_bounds base b a).2 ?_
  rw [(base _).length_eq,(base _).length_eq,same]
  exact add_le_add_left (prefix_weight b a _ le_rfl) _

theorem strict (base : BaseRule.{u})
    (h : length (omegaMap (first b a)) < length (omegaMap b)) :
    length (first b a) < length b :=
  lt_of_le_of_ne (first_bounds base b a).1 (fun e => h.ne (equality b a base e))

end Dissertation.Phase2.Signs.Deletion
