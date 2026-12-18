import SurrealAnalysis.Runs.P2SignProducts
import SurrealAnalysis.Runs.P2SignConcat
import SurrealAnalysis.Runs.P2SignPlus
import SurrealAnalysis.Uniformity.ConsequencesOfCuts

/-! Theorem 21. Regroup the individual repetitions of Gonshor 5.12(a).
The coefficient has its first plus removed before multiplication of widths. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Coefficient
open Ordinal _root_.Order Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_zero length_neg)
open Dissertation.SurdReview (omegaMap)
open Dissertation.Phase2.Cuesta (real real_strict)
open Dissertation.CutReview (negate_prior)
variable (x : Surreal.{u}) (k : Ordinal.{u})

def expand (a b : Ordinal.{u} → Ordinal.{u}) (i : Ordinal.{u}) :=
  joinPairs (fun j => k * a j) (fun j => k * b j) i

theorem scaled (hk : 0 < k) (a b : Ordinal.{u} → Ordinal.{u}) (i : Ordinal.{u}) :
    offsets (fun j => k * a j) (fun j => k * b j) i = k * offsets a b i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp [offsets]
  | H₂ i ih =>
    unfold offsets at *
    rw [sum_succ,sum_succ,ih,mul_add,mul_add]
  | H₃ i l ih =>
    letI : Nonempty (Set.Iio i) := ⟨⟨0,l.pos⟩⟩
    unfold offsets
    rw [sum_limit _ _ l,sum_limit _ _ l,(isNormal_mul_right hk).map_iSup]
    exact iSup_congr fun j => ih j j.property

theorem repeat_sign (hk : 0 < k) (a b : Ordinal.{u} → Ordinal.{u}) (i j : Ordinal.{u})
    (l : j < k * offsets a b i) :
    (word (expand k a b i)).plus j = (word (joinPairs a b i)).plus (j / k) := by
  rw [expand,Bool.eq_iff_iff,read_joinPairs (l.trans_eq (scaled k hk a b i).symm),
    read_joinPairs ((Ordinal.div_lt hk.ne').mpr l)]
  simp_rw [scaled k hk,← mul_add,Ordinal.le_div hk.ne',Ordinal.div_lt hk.ne']

def rest (i : Ordinal.{u}) := if i = 0 then alpha x i - 1 else alpha x i

theorem begins (p : 0 < x) : 1 ≤ alpha x 0 := by
  have h := visible (zero_prefix x) p
  rw [length_zero,Word.sym] at h
  have l : 0 < length x := Ordinal.pos_iff_ne_zero.mpr (mt length_eq_zero_iff.mp p.ne')
  rw [if_pos (show 0 < (word x).len from l)] at h
  have b : (word x).plus 0 = true := by split at h <;> simp_all
  rw [alpha,Pairs.start_zero,Ordinal.sub_zero]
  apply one_le_iff_pos.mpr
  exact lt_of_not_ge fun g => by
    have u := g.antisymm (Ordinal.zero_le _)
    have v := Pairs.mid_minus (word x) (u.trans_lt l)
    rw [u,b] at v
    contradiction

theorem offset (p : 0 < x) {i : Ordinal.{u}} (l : 0 < i) :
    offsets (alpha x) (beta x) i = 1 + offsets (rest x) (beta x) i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => exact (lt_irrefl _ l).elim
  | H₂ i ih =>
    unfold offsets at *
    rw [sum_succ,sum_succ]
    rcases eq_or_ne i 0 with rfl|n
    · simp only [sum_zero,zero_add,rest,if_true,← add_assoc,Ordinal.add_sub_cancel_of_le (begins x p)]
    rw [ih (Ordinal.pos_iff_ne_zero.mpr n),rest,if_neg n,add_assoc]
  | H₃ i hi ih =>
    letI : Nonempty (Set.Iio i) := ⟨⟨0,l⟩⟩
    unfold offsets
    rw [sum_limit _ _ hi,sum_limit _ _ hi,(isNormal_add_right 1).map_iSup]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro j
      refine le_trans ?_ (Ordinal.le_iSup (fun t : Set.Iio i => 1 + offsets (rest x) (beta x) t) j)
      rcases (Ordinal.zero_le j.val).eq_or_lt with h|h
      · rw [← h,sum_zero]; exact Ordinal.zero_le _
      exact (ih j j.property h).le
    apply Ordinal.iSup_le
    intro j
    have u := hi.succ_lt j.property
    refine le_trans ?_ (Ordinal.le_iSup (fun t : Set.Iio i => offsets (alpha x) (beta x) t) ⟨_,u⟩)
    rw [ih _ u (succ_pos _)]
    exact add_le_add_left (sum_mono _ (le_succ _)) _

theorem omitted (p : 0 < x) : joinPairs (rest x) (beta x) (phi x) = dropFirst x := by
  have h : 0 < phi x := Ordinal.pos_iff_ne_zero.mpr fun e =>
    p.ne' (length_eq_zero_iff.mp (by rw [length_sum,e,sum_zero]))
  have l : length x = 1 + offsets (rest x) (beta x) (phi x) :=
    (length_sum x).trans (offset x p h)
  have m : length x - 1 = offsets (rest x) (beta x) (phi x) := by
    rw [l,Ordinal.add_sub_cancel]
  have e := (length_joinPairs (rest x) (beta x) (phi x)).trans
    (m.symm.trans (length_dropFirst x).symm)
  refine prefix_unique ⟨e.le,?_⟩ (extends_refl _) e
  intro j g
  have b := g.trans_eq (length_joinPairs _ _ _)
  have q := b.trans_eq m.symm
  rw [read_dropFirst _ _ q,Bool.eq_iff_iff,read_joinPairs b,
    plus_iff x ((add_lt_add_left b 1).trans_eq l.symm)]
  apply exists_congr
  intro i
  change _ ↔ i < phi x ∧ offsets (alpha x) (beta x) i ≤ _ ∧
    _ < offsets (alpha x) (beta x) i + alpha x i
  rcases eq_or_ne i 0 with rfl|n
  · simp only [offsets,sum_zero,Ordinal.zero_le,true_and,zero_add,rest,if_true]
    rw [and_iff_right h,and_iff_right h,← add_lt_add_iff_left 1,Ordinal.add_sub_cancel_of_le (begins x p)]
  rw [offset x p (Ordinal.pos_iff_ne_zero.mpr n),add_assoc,add_le_add_iff_left,
    add_lt_add_iff_left,rest,if_neg n]

def repeated (x : Surreal.{u}) :=
  realize ⟨k * length x,fun j => (word x).plus (j.val / k)⟩

theorem blocks (p : 0 < x) (hk : 0 < k) :
    repeated k (dropFirst x) = expand k (rest x) (beta x) (phi x) := by
  have l : length (dropFirst x) = offsets (rest x) (beta x) (phi x) :=
    (congrArg length (omitted x p).symm).trans (length_joinPairs _ _ _)
  let s : Sequence := ⟨k * length (dropFirst x),fun j => (word (dropFirst x)).plus (j.val/k)⟩
  have e : length (realize s) = length (expand k (rest x) (beta x) (phi x)) := by
    rw [length_realize,expand,length_joinPairs]
    exact (congrArg (k * ·) l).trans (scaled k hk _ _ _).symm
  refine prefix_unique ⟨e.le,?_⟩ (extends_refl _) e
  intro j g
  have u := g.trans_eq (length_realize s)
  rw [repeat_sign k hk _ _ _ j (u.trans_eq (congrArg (k * ·) l)),omitted x p]
  exact realize_sign s j u

def Rule : Prop := ∀ (a : Surreal.{u}) (r : ℝ), 0 < r →
  omegaMap a * real r = concat (omegaMap a) (repeated (omega0 ^ plusCount a) (dropFirst (real r)))

def formula (a y : Surreal.{u}) := concat (omegaMap a)
  (expand (omega0 ^ plusCount a) (rest y) (beta y) (phi y))

theorem positive (rule : Rule.{u}) (r : ℝ) (hr : 0 < r) :
    omegaMap x * real r = formula x (real r) := by
  have p : (0 : Surreal.{u}) < real r := (map_zero real).symm.trans_lt (real_strict hr)
  rw [rule x r hr,formula,blocks _ _ p (opow_pos _ omega0_pos)]

theorem negative (rule : Rule.{u}) (r : ℝ) (hr : r < 0) :
    omegaMap x * real r = -formula x (real (-r)) := by
  rw [← positive x rule _ (neg_pos.mpr hr),map_neg,mul_neg,neg_neg]

theorem reverse (i : Ordinal.{u}) (hi : i < length x) :
    (word (-x)).plus i = !(word x).plus i := by
  let y := restrict x i hi.le
  have p : Dissertation.SurdReview.Prior y x := prior_iff_restrict.mpr ⟨i,hi,rfl⟩
  have q := negate_prior p
  have l : length y = i := length_restrict _ _
  have n : length (-y) = i := (length_neg y).trans l
  have h : i < (word x).len := hi
  have g : i < (word (-x)).len := hi.trans_eq (length_neg x).symm
  rcases lt_or_gt_of_ne p.2 with t|t
  · have a := visible p.1 t
    have b := hidden q.1 (neg_lt_neg t)
    rw [l,Word.sym,if_pos h] at a
    rw [n,Word.sym,if_pos g] at b
    split at a <;> split at b <;> simp_all
  have a := hidden p.1 t
  have b := visible q.1 (neg_lt_neg t)
  rw [l,Word.sym,if_pos h] at a
  rw [n,Word.sym,if_pos g] at b
  split at a <;> split at b <;> simp_all

end Dissertation.Phase2.Signs.Coefficient
