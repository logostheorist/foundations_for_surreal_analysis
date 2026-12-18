import SurrealAnalysis.Paths.P2PathTail

/-! Descend from a common log-atomic hit to bound the log difference
of tail derivatives. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "Atom" => LogAtomic logValue
variable {x y z : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}
variable {P : Branch x} {Q : Branch y} {i : ℕ}

theorem node_ne (P : Branch x) (i : ℕ) : P.val i ≠ 0 := by
  cases i with
  | zero => exact term_ne P.property.1
  | succ i => exact term_ne (P.property.2 i)

theorem node_large (P : Branch x) (p : 0 < i) : Large |P.val i| := by
  cases i with
  | zero => omega
  | succ i => exact large_abs (ell_infinite (P.property.2 i))

def delta (d : Surreal.{u} → Surreal.{u}) (P : Branch x) (Q : Branch y) (i : ℕ) :=
  logValue |tailValue d P i| - logValue |tailValue d Q i|

theorem delta_step (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0) (i : ℕ) :
    delta d P Q i = logValue |P.val i| - logValue |Q.val i| + delta d P Q (i+1) := by
  rw [delta,delta,(live_tail h a i).2,(live_tail h b i).2,abs_mul,abs_mul,
    inverse_product (abs_pos.mpr (node_ne P i)) (abs_pos.mpr (live_tail h a (i+1)).1),
    inverse_product (abs_pos.mpr (node_ne Q i)) (abs_pos.mpr (live_tail h b (i+1)).1)]
  ring

theorem atom_pos (h : Pre d) (a : Atom x) : 0 < d x := by
  obtain ⟨r,p,z,e⟩ := h.1 x a
  rw [e]
  exact mul_pos (real_pos p) (omega_pos _)

theorem small_add (a : ¬ Dom x y) (b : ¬ Dom x z) : ¬ Dom x (y+z) := by
  intro k
  rcases Dom.total y z with l|l
  · exact b (k.trans (l.add (Dom.refl _)))
  exact a (k.trans ((Dom.refl _).add l))

theorem delta_small (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0) (p : 0 < i) :
    ¬ Dom (max |P.val i| |Q.val i|) (delta d P Q i) := by
  obtain ⟨j,ij,t⟩ := hit_after h a i
  obtain ⟨k,jk,s⟩ := hit_after h b j
  have w := (persistent h P t jk).1
  have base : ¬ Dom (max |P.val k| |Q.val k|) (delta d P Q k) := by
    rw [delta,tail_hit h w,tail_hit h s,abs_of_pos w.1.pos,abs_of_pos s.1.pos,
      abs_of_pos (atom_pos h w),abs_of_pos (atom_pos h s)]
    exact h.2.1 _ _ w s
  have ik := ij.trans jk
  clear ij jk
  induction ik using Nat.decreasingInduction with
  | self => exact base
  | of_succ i _ ih =>
    have l : ¬ Dom (max |P.val i| |Q.val i|) (logValue |P.val i|) := by
      intro e
      exact (path_growth P p).2.2 ((Dom.of_le (by rw [abs_of_nonneg
        ((abs_nonneg (P.val i)).trans (le_max_left _ |Q.val i|))]; exact le_max_left _ _)).trans e)
    have r : ¬ Dom (max |P.val i| |Q.val i|) (logValue |Q.val i|) := by
      intro e
      exact (path_growth Q p).2.2 ((Dom.of_le (by rw [abs_of_nonneg
        ((abs_nonneg (P.val i)).trans (le_max_left _ |Q.val i|))]; exact le_max_right _ _)).trans e)
    rw [delta_step h a b,sub_eq_add_neg]
    apply small_add (small_add l (by simpa only [Dom,abs_neg] using r))
    intro e
    have u := e.trans ((Dom.total _ _).resolve_right (ih (by omega)))
    rcases le_total |P.val (i+1)| |Q.val (i+1)| with v|v
    · rw [max_eq_right v] at u
      exact r (u.trans (by simpa only [Dom,abs_abs] using (path_growth Q p).2.1))
    rw [max_eq_left v] at u
    exact l (u.trans (by simpa only [Dom,abs_abs] using (path_growth P p).2.1))

end Dissertation.Phase2.Paths
