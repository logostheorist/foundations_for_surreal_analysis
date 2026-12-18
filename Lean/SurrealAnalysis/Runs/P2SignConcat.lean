import SurrealAnalysis.Trees.P2SignTree
import SurrealAnalysis.NormalForms.Translation

/-! Concatenation and deletion of the leading sign in the sign sequence
preliminaries. The second argument starts at ordinal index length x. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_zero)
open Ordinal Order

def concat (x y : Surreal.{u}) : Surreal.{u} :=
  realize ⟨length x + length y,fun i =>
    if i.val < length x then (word x).plus i.val else (word y).plus (i.val - length x)⟩

@[simp] theorem length_concat (x y : Surreal.{u}) :
    length (concat x y) = length x + length y := length_realize _

private theorem read_concat (x y : Surreal.{u}) (i : Ordinal.{u}) (h : i < length x + length y) :
    (word (concat x y)).plus i =
      if i < length x then (word x).plus i else (word y).plus (i - length x) :=
  realize_sign ⟨length x + length y, fun j =>
    if j.val < length x then (word x).plus j.val else (word y).plus (j.val - length x)⟩ i h

theorem concat_left (x y : Surreal.{u}) : Dissertation.B025.Extends x (concat x y) := by
  have l := Ordinal.le_add_right (length x) (length y)
  refine ⟨l.trans_eq (length_concat _ _).symm,?_⟩
  intro i h
  rw [read_concat _ _ _ (h.trans_le l), if_pos (show i < length x from h)]

theorem concat_right (x y : Surreal.{u}) (j : Ordinal.{u}) (h : j < length y) :
    (word (concat x y)).plus (length x + j) = (word y).plus j := by
  rw [read_concat _ _ _ (add_lt_add_left h _),if_neg (not_lt.mpr (Ordinal.le_add_right _ _)),
    Ordinal.add_sub_cancel]

/-- The tail has the order type obtained by removing an initial singleton.
For infinite length, removing the first sign can preserve length. -/
def dropFirst (x : Surreal.{u}) : Surreal.{u} :=
  realize ⟨length x - 1,fun i => (word x).plus (1 + i.val)⟩

theorem length_dropFirst (x : Surreal.{u}) : length (dropFirst x) = length x - 1 :=
  length_realize _

theorem read_dropFirst (x : Surreal.{u}) (i : Ordinal.{u}) (h : i < length x - 1) :
    (word (dropFirst x)).plus i = (word x).plus (1 + i) :=
  realize_sign ⟨length x - 1,fun j => (word x).plus (1 + j.val)⟩ i h

private theorem reattach {x : Surreal.{u}} (a : x ≠ 0) (b : Bool) (e : (word x).plus 0 = b) :
    concat (child 0 b) (dropFirst x) = x := by
  have lp : 0 < length x := lt_of_le_of_ne (Ordinal.zero_le _) (Ne.symm (mt length_eq_zero_iff.mp a))
  have l : 1 ≤ length x := one_le_iff_pos.mpr lp
  have len : length (child (0 : Surreal.{u}) b) = 1 := by simp
  have he : length (concat (child 0 b) (dropFirst x)) = length x := by
    rw [length_concat,len,length_dropFirst,Ordinal.add_sub_cancel_of_le l]
  refine prefix_unique ⟨he.le,?_⟩ (extends_refl _) he
  intro i hi
  have t := hi.trans_eq he
  rw [read_concat _ _ _ (hi.trans_eq (length_concat _ _)), len]
  split
  next h =>
    have s : i = 0 := (lt_one_iff_zero).mp h
    rw [s,e,← length_zero.{u},last_sign]
  next h =>
    have g := Ordinal.add_sub_cancel_of_le (le_of_not_gt h)
    rw [read_dropFirst,g]
    exact (add_lt_add_iff_left 1).mp (by rw [g, Ordinal.add_sub_cancel_of_le l]; exact t)

def flat (x : Surreal.{u}) (_h : 0 < x) := dropFirst x

def sharp (x : Surreal.{u}) (_h : x < 0) := dropFirst x

theorem restore_flat (x : Surreal.{u}) (h : 0 < x) :
    concat (child 0 true) (flat x h) = x := by
  apply reattach h.ne'
  have p := visible (zero_prefix x) h
  rw [length_zero, Word.sym] at p
  split at p <;> simp_all

theorem restore_sharp (x : Surreal.{u}) (h : x < 0) :
    concat (child 0 false) (sharp x h) = x := by
  apply reattach h.ne
  have p := hidden (zero_prefix x) h
  rw [length_zero, Word.sym] at p
  split at p <;> simp_all

end Dissertation.Phase2.Signs
