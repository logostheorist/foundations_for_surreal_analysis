import SurrealAnalysis.Runs.P2DeletionBounds
import SurrealAnalysis.Passing.Passing

/-! Rule I for two consecutive exponents. The predicate tests agreement
through the minus itself. No condition on the preceding coefficient. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Deletion
open Ordinal _root_.Order Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_zero)
open Dissertation.SurdReview (omegaMap)
open Stretch

def retain (b a : Surreal.{u}) (i : Ordinal.{u}) :=
  ¬ ((word b).sym i = 0 ∧ (word b).Through (word a) i)

def first (b a : Surreal.{u}) : Surreal.{u} :=
  let w := (word b).keep (retain b a)
  realize ⟨w.len,fun i => w.plus i.val⟩

theorem subword (b a : Surreal.{u}) :
    Subword b (first b a) ((word b).atPos (retain b a)) := by
  let w := (word b).keep (retain b a)
  let s : Sequence := ⟨w.len,fun i => w.plus i.val⟩
  refine keep _ (length_realize s) ?_
  intro i h
  exact realize_sign s i (h.trans_eq (length_realize s))

theorem first_bounds (base : BaseRule.{u}) (b a : Surreal.{u}) :
    length (first b a) ≤ length b ∧
    length (omegaMap (first b a)) ≤ length (omegaMap b) :=
  weak base (subword b a)

def upper : Surreal.{u} := child (child 0 false) true

theorem first_two :
    (word long.{u}).sym 0 = 0 ∧ (word upper.{u}).sym 0 = 0 ∧
    (word long.{u}).sym 1 = 0 ∧ (word upper.{u}).sym 1 = 2 := by
  have z (x : Surreal.{u}) (b : Bool) (i) (h : i < length x) :
      (word (child x b)).sym i = (word x).sym i := by
    have l := h.trans (lt_succ _)
    simp only [Word.sym,show (word (child x b)).len = succ (length x) from length_child _ _,
      show (word x).len = length x from rfl,if_pos l,if_pos h,child_sign x b i h.le]
  have last (x : Surreal.{u}) (b : Bool) :
      (word (child x b)).sym (length x) = if b then 2 else 0 := by
    rw [Word.sym,if_pos (show length x < (word (child x b)).len from
      (lt_succ _).trans_eq (length_child x b).symm),last_sign]
  have u := last (0 : Surreal.{u}) false
  have v := last (child (0 : Surreal.{u}) false) false
  have w := last (child (0 : Surreal.{u}) false) true
  simp only [length_child,length_zero,zero_add] at u v w
  unfold long tail upper
  constructor
  · rw [z _ _ 0 (by simp),z _ _ 0 (by simp),z _ _ 0 (by simp)]; exact u
  refine ⟨?_,?_,w⟩
  · rw [z _ _ 0 (by simp)]; exact u
  rw [z _ _ 1 (by simp),z _ _ 1 (by simp)]; exact v

theorem applies : Passing.Red long.{u} upper := by
  obtain ⟨l,r,m,p⟩ := first_two.{u}
  refine ⟨Address.compare.mp ⟨1,?_,by rw [m,p]; decide⟩,
    0,l,r,fun _ h => (h.not_le (Ordinal.zero_le _)).elim⟩
  intro i h
  rw [Ordinal.lt_one_iff_zero.mp h,l,r]

theorem retained (i : Ordinal.{u}) : retain long upper i ↔ i ≠ 0 := by
  obtain ⟨l,r,m,p⟩ := first_two.{u}
  constructor
  · rintro h rfl
    exact h ⟨l,fun j hj => by rw [hj.antisymm (Ordinal.zero_le j),l,r]⟩
  rintro n ⟨_,e⟩
  have t := e 1 (one_le_iff_pos.mpr (Ordinal.pos_iff_ne_zero.mpr n))
  rw [m,p] at t
  contradiction

theorem enumeration : (word long.{u}).atPos (retain long upper) = (1 + ·) := by
  have t : (word long.{u}).tape (retain long upper) = Set.range (1 + ·) := by
    ext i
    change (i < length long → retain long upper i) ↔ _
    rw [retained]
    constructor
    · intro h
      have n : i ≠ 0 := fun e => h (by rw [e]; simp [long,tail]) e
      exact ⟨i-1,Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr (Ordinal.pos_iff_ne_zero.mpr n))⟩
    rintro ⟨j,rfl⟩ _
    exact (zero_lt_one.trans_le (Ordinal.le_add_right 1 j)).ne'
  rw [Word.atPos,t]
  exact enumOrd_range (isNormal_add_right 1).strictMono

def Shift (x y : Surreal.{u}) := length x = 1 + length y ∧
  ∀ i < length y, (word x).plus (1+i) = (word y).plus i

theorem Shift.child_pair {x y : Surreal.{u}} (s : Shift x y) (b : Bool) :
    Shift (child x b) (child y b) := by
  refine ⟨by rw [length_child,length_child,s.1,add_assoc],?_⟩
  intro i h
  rw [length_child] at h
  rcases (le_of_lt_succ h).eq_or_lt with rfl|g
  · rw [← s.1,last_sign,last_sign]
  have t := (add_lt_add_left g 1).trans_eq s.1.symm
  rw [child_sign _ _ _ t.le,if_pos t,child_sign _ _ _ g.le,if_pos g,s.2 i g]

theorem exact_deletion : first long.{u} upper = short := by
  have u : Shift (child (0 : Surreal.{u}) false) 0 :=
    ⟨by simp,fun _ h => (h.not_le (by simp)).elim⟩
  have s : Shift long.{u} short := ((u.child_pair false).child_pair true).child_pair true
  have v := subword long.{u} upper
  rw [enumeration] at v
  have e : length (first long.{u} upper) = length short := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (v.inside _ h).ne s.1.symm
    apply le_of_not_gt
    intro h
    have g := (word long.{u}).rank_ge (retain long upper) (length long)
    rw [enumeration] at g
    have q : length (first long.{u} upper) = (word long).rank (retain long upper) (length long) :=
      length_realize _
    rw [q] at h
    exact (add_lt_add_left h 1).not_le (s.1.ge.trans g)
  refine prefix_unique ⟨e.le,fun i h => (v.read i h).trans (s.2 i (h.trans_eq e))⟩
    (extends_refl _) e

theorem counterexample (base : BaseRule.{u}) :
    Passing.Red long.{u} upper ∧ length (first long.{u} upper) < length long.{u} ∧
    length (omegaMap (first long.{u} upper)) = length (omegaMap long.{u}) := by
  rw [exact_deletion]
  exact ⟨applies,strict_word,(equal_images base).1.trans (equal_images base).2.symm⟩

end Dissertation.Phase2.Signs.Deletion
