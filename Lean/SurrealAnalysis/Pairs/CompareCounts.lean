import SurrealAnalysis.Pairs.Counting

/-! Two counts agree after deleting finite remainders if a gap in
either set contains only finitely many points of the other. -/
noncomputable section
universe u
namespace Dissertation.B045.Word
open Ordinal Order
variable {w : Word.{u}} {P Q : Ordinal.{u} → Prop} {i j k : Ordinal.{u}}

def flat (w : Word.{u}) (P : Ordinal.{u} → Prop) (i j : Ordinal.{u}) :=
  infPart (w.rank P i) = infPart (w.rank P j)

theorem flat_step (w : Word.{u}) (P : Ordinal.{u} → Prop) (l : i < w.len) :
    w.flat P i (succ i) := by
  rw [flat,rank_next l]
  split
  · simpa only [Nat.cast_one] using (inf_add_nat (w.rank P i) 1).symm
  · rfl

theorem flat_empty (u : i ≤ j) (v : j ≤ w.len)
    (h : ∀ k, i ≤ k → k < j → ¬P k) : w.flat P i j :=
  congrArg infPart (rank_same u v h)

theorem flat.sub (a : w.flat P i j) {l} (u : i ≤ k) (r : k ≤ l) (v : l ≤ j) :
    w.flat P k l := by
  apply le_antisymm (inf_mono (w.rank_mono _ r))
  exact ((inf_mono (w.rank_mono _ v)).trans_eq (Eq.symm a)).trans (inf_mono (w.rank_mono _ u))

theorem flat.trans (a : w.flat P i j) (b : w.flat P j k) : w.flat P i k :=
  Eq.trans a b

theorem flat_of_gap (w : Word.{u}) (P Q : Ordinal.{u} → Prop)
    (g : ∀ i j, i ≤ j → j ≤ w.len → (∀ k, i ≤ k → k < j → ¬P k) → w.flat Q i j)
    (u : i ≤ j) (v : j ≤ w.len) (f : w.flat P i j) : w.flat Q i j := by
  obtain ⟨n,eq⟩ := Dissertation.B045.split (w.rank P j)
  have le : w.rank P j ≤ w.rank P i + n := by
    conv => lhs; rw [← eq,← show infPart (w.rank P i) = infPart (w.rank P j) from f]
    exact add_le_add_right (inf_le _) _
  clear eq f
  induction n generalizing i with
  | zero =>
    rw [Nat.cast_zero,add_zero] at le
    exact g i j u v (fun _ l r h =>
      (not_le_of_gt (rank_strict h r)) (le.trans (w.rank_mono _ l)))
  | succ n ih =>
    rcases (w.rank_mono P u).eq_or_lt with e|l
    · exact g i j u v (fun _ l r h =>
        (not_le_of_gt (rank_strict h r)) (e.ge.trans (w.rank_mono _ l)))
    let t := w.atPos P (w.rank P i)
    have it : i ≤ t := w.rank_ge _ _
    have tj : t < j := (w.rank_iff _ _ _).mp l
    have m : w.flat Q i t := g _ _ it (tj.le.trans v) (fun k l r a =>
      (not_le_of_gt r) ((w.increasing P).monotone (w.rank_mono P l) |>.trans_eq
        (w.at_rank _ (fun _ => a))))
    refine (m.trans (w.flat_step _ (tj.trans_le v))).trans (ih (succ_le_of_lt tj) ?_)
    have ht : w.rank P i < w.rank P (succ t) := (w.rank_iff _ _ _).mpr (lt_succ t)
    rw [Nat.cast_succ,← add_assoc] at le
    refine le.trans ?_
    have e : w.rank P i + n + 1 = succ (w.rank P i) + n := by
      rw [show succ (w.rank P i) = w.rank P i + 1 from rfl,add_assoc,add_assoc,
        ← Nat.cast_one,← Nat.cast_add,← Nat.cast_add,Nat.add_comm]
    rw [e]
    exact add_le_add_right (succ_le_of_lt ht) _

theorem compare_ranks (w : Word.{u}) (P Q : Ordinal.{u} → Prop)
    (g : ∀ i j, i ≤ j → j ≤ w.len → (∀ k, i ≤ k → k < j → ¬P k) → w.flat Q i j)
    (v : j ≤ w.len) : infPart (w.rank Q j) ≤ infPart (w.rank P j) := by
  induction j using Ordinal.induction with
  | h j ih =>
    by_contra! h
    let t := w.atPos Q (infPart (w.rank P j))
    have tj : t < j := (w.rank_iff _ _ _).mp (h.trans_le (inf_le _))
    have u := tj.le.trans v
    have eq : w.rank Q t = infPart (w.rank P j) :=
      (w.increasing Q).injective (w.at_rank Q (fun _ => w.member _ _ (tj.trans_le v)))
    have e : infPart (w.rank Q t) = infPart (w.rank P j) := by
      rw [eq,infPart,infPart, mul_div_cancel _ omega0_ne_zero]
    have p : w.flat P t j := le_antisymm (inf_mono (w.rank_mono _ tj.le))
      (e.ge.trans (ih _ tj u))
    exact h.ne (e.symm.trans (flat_of_gap w P Q g tj.le v p))

end Dissertation.B045.Word
