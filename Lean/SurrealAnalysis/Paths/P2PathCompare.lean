import SurrealAnalysis.Paths.P2PathDifference

/-! Fact 9(5–7). A power of the next term absorbs the tail ratio. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "Atom" => LogAtomic logValue
variable {x y z : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}
variable {P : Branch x} {Q : Branch y} {i : ℕ}

theorem delta_bound (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0) (p : 0 < i) :
    ∃ n : ℕ, delta d P Q i ≤ (n : Surreal.{u}) * logValue |P.val i| := by
  have s := delta_small h a b (Nat.zero_lt_succ i)
  have l : Large (logValue |P.val i|) := Concrete.down (node_large P p) 1
  have r : Large (logValue |Q.val i|) := Concrete.down (node_large Q p) 1
  have t := (path_growth P p).2.1
  obtain ⟨n,v⟩ := t
  rw [abs_of_pos l.pos] at v
  refine ⟨n+1,?_⟩
  rw [delta_step h a b,Nat.cast_succ,add_mul,one_mul]
  rcases le_total |P.val (i+1)| |Q.val (i+1)| with u|u
  · rw [max_eq_right u] at s
    have j : delta d P Q (i+1) ≤ logValue |Q.val i| := by
      by_contra! w
      apply s
      have g := (path_growth Q p).2.1
      rw [Dom,abs_abs]
      exact g.trans (Dom.of_le (by rw [abs_of_pos r.pos]; exact w.le.trans (le_abs_self _)))
    linarith only [j,v,abs_nonneg (P.val (i+1))]
  rw [max_eq_left u] at s
  have j : delta d P Q (i+1) ≤ |P.val (i+1)| := by
    by_contra! w
    exact s (Dom.of_le (by rw [abs_abs]; exact w.le.trans (le_abs_self _)))
  linarith only [j,v,r.pos]

theorem exp_nat (z : Surreal.{u}) (n : ℕ) :
    candidate (n*z) = candidate z ^ n := by
  induction n with
  | zero => simp [at_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,addition,ih,pow_succ]

theorem tail_index (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0) (p : 0 < i) :
    ∃ n : ℕ, ind (tailValue d P i) ≤ ind (P.val i ^ n) + ind (tailValue d Q i) := by
  obtain ⟨n,t⟩ := delta_bound h a b p
  have c := (live_tail h a i).1
  have e := (live_tail h b i).1
  have f := node_ne P i
  refine ⟨n,?_⟩
  rw [← ind_mul (pow_ne_zero _ f) e,ind_le_ind c (mul_ne_zero (pow_ne_zero _ f) e)]
  apply Dom.of_le
  rw [delta,sub_le_iff_le_add] at t
  have k := exponential.2.1.monotone t
  rw [addition,exp_nat,exp_log onto (abs_pos.mpr c),exp_log onto (abs_pos.mpr e),
    exp_log onto (abs_pos.mpr f)] at k
  rwa [abs_mul,abs_pow]

theorem strict_at (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0)
    (s : ∀ k : ℕ, ¬ Dom (Q.val i / P.val i) (P.val (i+1)^k)) :
    ind (tailValue d P i) < ind (tailValue d Q i) := by
  obtain ⟨n,t⟩ := tail_index h a b (Nat.zero_lt_succ i)
  have u := lt_of_not_ge (mt (ind_le_ind (div_ne_zero (node_ne Q i) (node_ne P i))
    (pow_ne_zero n (node_ne P (i+1)))).mp (s n))
  rw [div_eq_mul_inv,ind_mul (node_ne Q i) (inv_ne_zero (node_ne P i)),
    ind_inv (node_ne P i)] at u
  rw [(live_tail h a i).2,(live_tail h b i).2,ind_mul (node_ne P i) (live_tail h a (i+1)).1,
    ind_mul (node_ne Q i) (live_tail h b (i+1)).1]
  linarith only [u,t]

theorem power_compare (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0)
    (l : ∀ m ≤ i, Dom (P.val m) (Q.val m))
    (s : ∀ k : ℕ, ¬ Dom (Q.val i / P.val i) (P.val (i+1)^k)) :
    ¬ Dom (value d Q) (value d P) := by
  have base := strict_at h a b s
  have go (j : ℕ) (t : j ≤ i) : ind (tailValue d P j) < ind (tailValue d Q j) := by
    induction t using Nat.decreasingInduction with
    | self => exact base
    | of_succ j p ih =>
      rw [(live_tail h a j).2,(live_tail h b j).2,ind_mul (node_ne P j) (live_tail h a (j+1)).1,
        ind_mul (node_ne Q j) (live_tail h b (j+1)).1]
      exact add_lt_add_of_le_of_lt ((ind_le_ind (node_ne P j) (node_ne Q j)).mpr
        (l j (Nat.le_of_succ_le p))) ih
  have k := go 0 (Nat.zero_le _)
  rwa [tail_zero,tail_zero,← not_le,ind_le_ind b a] at k

theorem missing_compare (h : Pre d) (a : value d P ≠ 0) (b : value d Q ≠ 0)
    (l : ∀ m ≤ i, Dom (P.val m) (Q.val m))
    (s : P.val (i+1) ∉ terms (ell (Q.val i))) :
    ¬ Dom (value d Q) (value d P) :=
  power_compare h a b l
    (missing_power (node_ne P i) (node_ne Q i) (l i le_rfl) (P.property.2 i) s)

end Dissertation.Phase2.Paths
