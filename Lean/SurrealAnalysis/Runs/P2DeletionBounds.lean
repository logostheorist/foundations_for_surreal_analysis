import SurrealAnalysis.Runs.P2SignStretchBase

/-! B200. A subsequence can only lower the plus count before a retained
position. This suffices for weak decrease, even if some pluses are lost. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Deletion
open Ordinal _root_.Order Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_zero)
open Dissertation.SurdReview (omegaMap)
open Omega Stretch

variable {x y : Surreal.{u}} {e : Ordinal.{u} → Ordinal.{u}}

structure Subword (x y : Surreal.{u}) (e : Ordinal.{u} → Ordinal.{u}) : Prop where
  inc : StrictMono e
  inside : ∀ i < length y, e i < length x
  read : ∀ i < length y, (word y).plus i = (word x).plus (e i)

theorem keep (p : Ordinal.{u} → Prop) (size : length y = (word x).rank p (length x))
    (read : ∀ i < length y, (word y).plus i = ((word x).keep p).plus i) :
    Subword x y ((word x).atPos p) :=
  ⟨(word x).increasing p,fun _ h => ((word x).rank_iff _ _ _).mp (h.trans_eq size),read⟩

theorem counts (s : Subword x y e) (i) (l : i ≤ length y) :
    countBefore y i ≤ countBefore x (e i) := by
  induction i using Ordinal.lt_wf.induction with
  | h i ih =>
    apply le_of_not_gt
    intro bad
    let j := (word y).atPos (positiveSign y) (countBefore x (e i))
    have lt : j < i := ((word y).rank_iff _ _ _).mp bad
    have p : positiveSign x (e j) := by
      rw [positiveSign,← s.read j (lt.trans_le l)]
      exact (word y).member (positiveSign y) _ (lt.trans_le l)
    have a : countBefore x (e i) ≤ countBefore y j := by
      apply le_of_not_gt
      intro g
      exact ((word y).increasing (positiveSign y) g).not_le ((word y).rank_ge _ j)
    exact ((ih j lt (lt.le.trans l)).trans_lt
      (Word.rank_strict (w := word x) p (s.inc lt))).not_le a

theorem weighted (s : Subword x y e) (i j) (l : i ≤ length y)
    (h : ∀ k < i, e k < j) : total y i ≤ total x j := by
  induction i using Ordinal.limitRecOn generalizing j with
  | H₁ => rw [total,sum_zero]; exact Ordinal.zero_le _
  | H₂ i ih =>
    have b := (le_succ i).trans l
    refine le_trans ?_ ((normal_total x).monotone (succ_le_iff.mpr (h i (lt_succ _))))
    rw [total,total,sum_succ,sum_succ]
    exact add_le_add (ih _ b (fun _ g => s.inc g))
      (opow_le_opow_right omega0_pos (add_le_add_right (counts s i b) 1))
  | H₃ i lim ih =>
    rw [total,sum_limit _ _ lim]
    exact Ordinal.iSup_le fun k => ih k k.property j (k.property.le.trans l)
      (fun t g => h t (g.trans k.property))

theorem weak (base : BaseRule.{u}) (s : Subword x y e) :
    length y ≤ length x ∧ length (omegaMap y) ≤ length (omegaMap x) := by
  refine ⟨le_of_not_gt fun g => (s.inside _ g).not_le (s.inc.id_le _),?_⟩
  rw [(base y).length_eq,(base x).length_eq]
  exact add_le_add_left (weighted s _ _ le_rfl s.inside) _

def tail (x : Surreal.{u}) := child (child x true) true
def short : Surreal.{u} := tail (child 0 false)
def long : Surreal.{u} := tail (child (child 0 false) false)

theorem strict_word : length short.{u} < length long := by
  simp only [short,long,tail,length_child,length_zero]
  exact lt_succ _

theorem child_size (base : BaseRule.{u}) (x : Surreal.{u}) (b : Bool) :
    length (omegaMap (child x b)) = length (omegaMap x) + omega0 ^ (count x + 1) := by
  have u := ((law_zero base).step x b).size
  rw [Veblen.phi_base] at u
  cases b <;> simpa only [Stretch.width,minus,if_true,if_neg Bool.false_ne_true,
    Dissertation.B060.phi_zero] using u

theorem equal_images (base : BaseRule.{u}) :
    length (omegaMap short) = omega0 ^ (2 : Ordinal.{u}) ∧
    length (omegaMap long) = omega0 ^ (2 : Ordinal.{u}) := by
  have a : count (0 : Surreal.{u}) = 0 := by simp [count,countBefore]
  have c (x : Surreal.{u}) (b : Bool) : count (child x b) = count x + if b then 1 else 0 :=
    (single x b).count_eq
  have z : length (omegaMap (0 : Surreal.{u})) = 1 := by
    rw [Dissertation.CutReview.om_zero,← Dissertation.SurdReview.emb_unit,
      Dissertation.B060.length_ordinal]
  simp only [short,long,tail,child_size base,c,a,z,if_true,if_neg Bool.false_ne_true,
    add_zero,zero_add,one_add_one_eq_two,opow_one,one_add_omega0]
  have t : omega0 + omega0 = omega0 * (1+1) := by rw [mul_add,mul_one]
  have u : omega0 ^ (2 : Ordinal.{u}) = omega0 * omega0 := by
    rw [← one_add_one_eq_two,opow_add,opow_one]
  constructor <;> apply add_omega0_opow
  · rw [t,u]
    exact (isNormal_mul_right omega0_pos).strictMono (by simpa using nat_lt_omega0 2)
  rw [t,u,← mul_add_one]
  exact (isNormal_mul_right omega0_pos).strictMono (by simpa using nat_lt_omega0 3)

end Dissertation.Phase2.Signs.Deletion
