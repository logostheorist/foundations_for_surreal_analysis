import SurrealAnalysis.Trees.P2SignSequence

/-! Background, Definitions 4 and 5. Decompose any ordinal sign word,
including words with a change of sign at a limit index. Every step takes a
maximal plus block and then a maximal minus block. All arithmetic is ordinary
ordinal arithmetic. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Pairs
open Dissertation.B045
open Ordinal Order
variable (w : Word.{u})

/-- First position at or after a starting position with sign `b`, or the end
if there is no such position. -/
def seek (b : Bool) (a : Ordinal.{u}) :=
  sInf {k | a ≤ k ∧ (k = w.len ∨ w.plus k = b)}

variable {w} {a i j k : Ordinal.{u}} {b : Bool}

theorem seek_spec (h : a ≤ w.len) :
    a ≤ seek w b a ∧ seek w b a ≤ w.len ∧ (seek w b a < w.len → w.plus (seek w b a) = b) := by
  let S := {k | a ≤ k ∧ (k = w.len ∨ w.plus k = b)}
  have m : w.len ∈ S := ⟨h,.inl rfl⟩
  have g : sInf S ∈ S := csInf_mem ⟨_,m⟩
  exact ⟨g.1, csInf_le' m, fun l => g.2.resolve_left l.ne⟩

theorem before_seek (h : a ≤ k) (l : k < seek w b a) : w.plus k ≠ b :=
  fun e => l.not_le (csInf_le' (s := {k | a ≤ k ∧ (k = w.len ∨ w.plus k = b)}) ⟨h,.inr e⟩)

variable (w)

def next (a : Ordinal.{u}) := seek w true (seek w false a)

theorem next_spec (h : a ≤ w.len) :
    a ≤ next w a ∧ next w a ≤ w.len ∧ (a < w.len → a < next w a) := by
  obtain ⟨x,y,z⟩ := seek_spec (b := false) h
  obtain ⟨l,m,n⟩ := seek_spec (b := true) y
  refine ⟨x.trans l,m,fun p => lt_of_le_of_ne (x.trans l) fun e => ?_⟩
  have eq := l.antisymm (e.ge.trans x)
  have q := n (e.symm.trans_lt p)
  rw [← eq, z (eq.trans_lt (e.symm.trans_lt p))] at q
  contradiction

/-- The start of pair `i`, constant at the length past the last pair. -/
def start (i : Ordinal.{u}) : Ordinal.{u} :=
  limitRecOn (C := fun _ => Ordinal.{u}) i 0 (fun _ => next w)
    (fun d _ h => ⨆ j : Set.Iio d, h j j.property)

@[simp] theorem start_zero : start w 0 = 0 := by rw [start,limitRecOn_zero]

theorem start_succ (i : Ordinal.{u}) : start w (succ i) = next w (start w i) := by
  rw [start,limitRecOn_succ]; rfl

theorem start_limit (h : i.IsLimit) : start w i = ⨆ j : Set.Iio i, start w j := by
  rw [start,limitRecOn_limit _ _ _ _ h]; rfl

theorem start_le (i : Ordinal.{u}) : start w i ≤ w.len := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ i ih => rw [start_succ]; exact (next_spec _ ih).2.1
  | H₃ i h ih => rw [start_limit _ h]; exact Ordinal.iSup_le fun j => ih _ j.property

theorem start_mono : Monotone (start w) := by
  intro i j h
  induction j using Ordinal.limitRecOn with
  | H₁ => rw [(Ordinal.zero_le i).antisymm h]
  | H₂ j ih =>
    rcases h.eq_or_lt with e|l
    · exact e ▸ le_rfl
    rw [start_succ]
    exact (ih (lt_succ_iff.mp l)).trans (next_spec w (start_le _ _)).1
  | H₃ j hj _ =>
    rcases h.eq_or_lt with e|l
    · exact e ▸ le_rfl
    rw [start_limit _ hj]
    exact Ordinal.le_iSup (fun k : Set.Iio j => start w k) ⟨i,l⟩

theorem advances (h : start w i < w.len) : start w i < start w (succ i) := by
  rw [start_succ]
  exact (next_spec _ h.le).2.2 h

/-- There is no uncovered interval before any start, even a limit start. -/
theorem earlier_pair (h : k < start w i) :
    ∃ j < i, start w j ≤ k ∧ k < start w (succ j) := by
  induction i using Ordinal.limitRecOn with
  | H₁ => rw [start_zero] at h; exact (h.not_le (Ordinal.zero_le k)).elim
  | H₂ i ih =>
    rcases lt_or_ge k (start w i) with l|l
    · obtain ⟨j,jl,a,b⟩ := ih l
      exact ⟨j,jl.trans (lt_succ _),a,b⟩
    exact ⟨i,lt_succ _,l,h⟩
  | H₃ i hi ih =>
    rw [start_limit _ hi] at h
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup.mp h
    obtain ⟨l,b,a,c⟩ := ih j j.property hj
    exact ⟨l,b.trans j.property,a,c⟩

theorem progress (h : start w i < w.len) : i ≤ start w i := by
  induction i using Ordinal.induction with
  | h i ih =>
    apply le_of_not_gt
    intro l
    have e := (start_mono w (succ_le_iff.mpr l))
    have t := (start_mono w l.le).trans_lt h
    exact ((ih _ l t).trans_lt (advances w t)).not_le e

theorem exhausted : start w w.len = w.len :=
  (start_le _ _).antisymm (le_of_not_gt (fun h => h.not_le (progress w h)))

def size := sInf {i | start w i = w.len}

theorem start_size : start w (size w) = w.len :=
  csInf_mem (s := {i | start w i = w.len}) ⟨w.len,exhausted w⟩

theorem active : i < size w ↔ start w i < w.len := by
  constructor
  · intro h
    exact lt_of_le_of_ne (start_le _ _) (fun e => h.not_le
      (csInf_le' (s := {i | start w i = w.len}) e))
  · intro h
    exact lt_of_not_ge fun l => h.not_le ((start_size w).symm.trans_le (start_mono w l))

def middle (i : Ordinal.{u}) := seek w false (start w i)

theorem begin_le_mid (i : Ordinal.{u}) : start w i ≤ middle w i :=
  (seek_spec (b := false) (start_le w i)).1

theorem mid_le_end (i : Ordinal.{u}) : middle w i ≤ start w (succ i) := by
  rw [start_succ]
  exact (seek_spec (b := true) (seek_spec (b := false) (start_le w i)).2.1).1

theorem mid_minus (h : middle w i < w.len) : w.plus (middle w i) = false :=
  (seek_spec (start_le w i)).2.2 h

theorem end_plus (h : start w (succ i) < w.len) : w.plus (start w (succ i)) = true := by
  rw [start_succ] at h ⊢
  exact (seek_spec (b := true) (seek_spec (b := false) (start_le w i)).2.1).2.2 h

theorem mid_lt_end (h : middle w i < w.len) : middle w i < start w (succ i) := by
  refine lt_of_le_of_ne (mid_le_end _ _) fun e => ?_
  have p := end_plus w (e.symm.trans_lt h)
  rw [← e, mid_minus _ h] at p
  contradiction

theorem positive_run (l : start w i ≤ k) (r : k < middle w i) : w.plus k = true :=
  Bool.eq_true_of_not_eq_false (before_seek l r)

theorem negative_run (l : middle w i ≤ k) (r : k < start w (succ i)) : w.plus k = false := by
  rw [start_succ] at r
  exact Bool.eq_false_of_not_eq_true (before_seek l r)

end Dissertation.Phase2.Signs.Pairs
