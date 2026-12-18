import SurrealAnalysis.Exponential.P2ExpTail

/-! A positive odd partial sum at a negative argument forces a finite
argument. Later odd sums improve it by a fixed power times a real constant. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.GuardComparison Finset Filter Cuesta
open scoped Dissertation.Phase2.Cuesta
variable {x a : Surreal.{u}} {n : ℕ}

def oddSum (x : Surreal.{u}) (n : ℕ) := T (-x) (2*n+1)

theorem odd_zero (x : Surreal.{u}) : oddSum x 0 = 1-x := by
  simp [oddSum,T,sum_range_succ,sub_eq_add_neg]

theorem pair (x : Surreal.{u}) (n : ℕ) :
    oddSum x (n+1) = oddSum x n +
      (x^(2*(n+1)) / F (2*(n+1)+1)) * (↑(2*(n+1)+1 : ℕ) - x) := by
  let k := 2*(n+1)
  have e : (-x)^k = x^k := by simp [k,pow_mul]
  change T (-x) (k+1) = T (-x) (2*n+1) + x^k / F (k+1) * (↑(k+1) - x)
  rw [T_sum,sum_range_succ,sum_range_succ,show range k = range (2*n+1+1) by
    congr 1,← T_sum,term,term,pow_succ,e]
  have j : F.{u} (k+1) = ↑(k+1 : ℕ) * F k := by
    simp only [F,Nat.factorial_succ,Nat.cast_mul]
  rw [j,Nat.cast_add,Nat.cast_one]
  have q := (F_pos.{u} k).ne'
  field_simp
  ring

theorem odd_bound (h : 0 < x) (g : 0 < oddSum x n) : x < ↑(2*n+1 : ℕ) := by
  induction n with
  | zero => simpa using sub_pos.mp ((odd_zero x) ▸ g : 0 < 1-x)
  | succ n ih =>
    by_contra! l
    rw [pair] at g
    have p := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (pow_nonneg h.le (2*(n+1))) (F_pos.{u} (2*(n+1)+1)).le) (sub_nonpos.mpr l)
    exact (ih (by linarith only [p,g])).not_le
      ((Nat.cast_le.mpr (by omega : 2*n+1 ≤ 2*(n+1)+1)).trans l)

theorem odd_step (h : 0 < x) (g : 0 < oddSum x n) :
    oddSum x n + x^(2*(n+1)) / F (2*(n+1)+1) ≤ oddSum x (n+1) := by
  have p : x+1 ≤ (↑(2*(n+1)+1 : ℕ) : Surreal.{u}) := by
    have q := odd_bound h g
    push_cast at q ⊢
    linarith
  rw [pair]
  exact add_le_add_left (le_mul_of_one_le_right
    (div_nonneg (pow_nonneg h.le _) (F_pos _).le) (by linarith only [p])) _

theorem odd_mono (h : 0 < x) (g : 0 < oddSum x n) {m : ℕ} (l : n ≤ m) :
    oddSum x n ≤ oddSum x m := by
  induction m, l using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact ih.trans ((le_add_of_nonneg_right (div_nonneg (pow_nonneg h.le _)
      (F_pos _).le)).trans (odd_step h (g.trans_le ih)))

theorem neg_factor (h : 0 < x) (m : a ∈ factors (-x)) :
    Bounded x ∧ ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, a + x^k * real c ≤ oddSum x n := by
  obtain ⟨p,j,rfl⟩ := m
  rw [weight,if_neg (neg_neg_of_pos h).not_le] at p ⊢
  have q := odd_bound h (n := j) p
  let k := 2*(j+1)
  refine ⟨⟨↑(2*j+1 : ℕ),by rw [map_natCast]; exact q.le⟩,k,
    1/((k+1).factorial : ℝ),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (j+1)] with n l
  rw [map_div₀,map_one,map_natCast,← div_eq_mul_one_div]
  have e := odd_step h (n := j) p
  exact e.trans (odd_mono h ((add_pos_of_pos_of_nonneg p
    (div_nonneg (pow_nonneg h.le _) (F_pos _).le)).trans_le e) l)

theorem pos_factor (h : 0 < x) (m : a ∈ factors x) :
    ∃ j, a = T x j := by
  obtain ⟨_,j,rfl⟩ := m
  exact ⟨j,if_pos h.le⟩

theorem in_pos (h : 0 < x) (n : ℕ) : T x n ∈ factors x :=
  ⟨zero_lt_one.trans_le (at_least_one h.le n),n,(if_pos h.le).symm⟩

theorem in_neg (h : 0 < x) (p : 0 < oddSum x n) : oddSum x n ∈ factors (-x) :=
  ⟨p,n,(if_neg (neg_neg_of_pos h).not_le).symm⟩

theorem odd_event {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n : ℕ in atTop, P (2*n+1) :=
  (tendsto_atTop_mono (f := id) (g := fun n : ℕ => 2*n+1)
    (fun n => by simp only [id]; omega) tendsto_id).eventually h

end Dissertation.Phase2.Compounds.Exponential
