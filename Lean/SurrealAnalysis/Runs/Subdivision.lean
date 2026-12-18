import SurrealAnalysis.Runs.OrderBlocks

/-! Dyadic grids on an arbitrary scale. Trim an interval by a positive
quantity from the *same* class. No smaller monomial is required. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {d : Scale.{u}} {x y z a b t : Surreal.{u}} {n : ℕ}

theorem trimmed (p : 0 < t) (h : Dom d.val t) (l : t ≤ d.part n) :
    Minimal t (d.part n + d.part n - t) (d.part n) := by
  induction n with
  | zero =>
    rw [part_zero] at l ⊢
    refine ⟨l,by linarith,?_⟩
    intro v u w
    have q := p.trans_le u
    exact d.first v q ⟨2,by
      rw [Nat.cast_ofNat,abs_of_pos q,abs_of_pos d.pos,two_mul]; linarith⟩
      (h.trans (Dom.of_le (by rw [abs_of_pos p,abs_of_pos q]; exact u)))
  | succ n ih =>
    rw [double_part]
    exact bisect p (double_part d n) (ih (by linarith only [l,p,d.double_part n]))
      (by linarith only [l,d.double_part n])

theorem gap_trim (p : 0 < t) (h : Dom d.val t) (l : t ≤ d.part n) :
    Gap (d.part n - t) (d.part n) := by
  intro z a
  rw [abs_lt] at a
  exact (trimmed p h l).2.2 _ (by linarith) (by linarith)

theorem grid_prefix (d : Scale.{u}) (n : ℕ) (k : ℤ)
    (v : |t - k*d.part n| < d.part n)
    (g : Dom d.val (d.part n - |t - k*d.part n|)) :
    (word (k*d.part n)).Prefix (word t) := by
  let w := d.part n - |t - k*d.part n|
  have b := sub_pos.mpr v
  obtain ⟨m,hm⟩ := g
  rw [abs_of_pos d.pos,abs_of_pos b] at hm
  have lt : d.part (m+1) < w := by
    by_contra! ne
    have c : (m : Surreal.{u}) < 2^(m+1) := by
      exact_mod_cast (Nat.lt_succ_self m).trans (Nat.lt_two_pow (m+1))
    have j := (mul_lt_mul_of_pos_right c (d.part_pos (m+1))).trans_eq (d.part_bound _)
    exact (not_le_of_gt j) (hm.trans (mul_le_mul_of_nonneg_left ne (Nat.cast_nonneg _)))
  have e' : d.part (m+1) ≤ d.part n := lt.le.trans (sub_le_self _ (abs_nonneg _))
  apply ((gap_trim (d.part_pos _) (d.part_dom _) e').int k).to_prefix
  unfold w at lt
  linarith

theorem half_prefix (d : Scale.{u}) (n : ℕ) :
    (word (d.part n)).Prefix (word (d.part (n+1))) := by
  have h := trimmed (d.part_pos (n+1)) (d.part_dom _) (show d.part (n+1) ≤ d.part n by
    linarith only [d.double_part n,d.part_pos (n+1)])
  exact min_prefix (.inr ⟨h.1,le_rfl,fun _ u v => h.2.2 _ u (v.trans h.2.1)⟩)

theorem no_overshoot (h : (word a).Prefix (word y))
    (g : (word y).Prefix (word (a+d.part (n+1))))
    (b : (word (a+d.part n)).Prefix (word a))
    (s : d.strict.Simple (a+d.part n)) :
    y ≤ a+d.part (n+1) := by
  by_contra! neg
  have l := d.part_pos (n+1)
  have j := d.double_part n
  have u : y < a+d.part n := prefix_gt b h (lt_add_of_pos_right _ (d.part_pos _))
  have r : (word (y-a)).Prefix (word (d.part (n+1))) := by
    apply reflect_upper (p := a) _ _ l.le (by linarith)
    · rw [add_sub_cancel]; exact h
    · rw [add_sub_cancel]; exact g
  let v := a+d.part n-y
  have p : 0 < v := sub_pos.mpr u
  have sm : d.strict.mem v := by
    intro dom
    have le : v ≤ d.part (n+1) := by unfold v; linarith
    have m := trimmed p dom le
    have t := m.2.2 (y-a) (by unfold v; linarith) (by unfold v; linarith)
    exact (not_le_of_gt (lt_of_le_of_ne r.1 (fun e =>
      (show y-a ≠ d.part (n+1) by linarith) (prefix_unique r ⟨le_rfl,fun _ _ => rfl⟩ e)))) t
  let B := a+d.part n
  have k : (word (d.part n)).Prefix (word v) := by
    have p₁ : (word (-B)).Prefix (word (-B+d.part n)) := by
      rw [show -B+d.part n = -a by unfold B; abel]
      exact reverse_prefix b
    have p₂ : (word (-B+d.part n)).Prefix (word (-B+v)) := by
      rw [show -B+d.part n = -a by unfold B; abel,
        show -B+v = -y by unfold B v; abel]
      exact reverse_prefix h
    exact reflect_upper p₁ p₂ p.le (by unfold v; linarith)
  have pref := chain_prefix (d.simplest (d.part_pos _) (d.small_part n) (d.part_dom n)) k
  have w := after_smaller (x := B) (y := a+d.part (n+1))
    (neg_ne_zero.mpr p.ne') (d.strict.neg sm)
    (by rw [abs_neg,abs_of_pos p]; exact pref)
    (by rw [d.strict.same s,show a+d.part n + -v = y by unfold v; abel]; exact g)
  rw [d.strict.same s,add_sub_add_left_eq_sub,show d.part (n+1)-d.part n = -d.part (n+1)
    by linarith] at w
  exact w ((d.part_dom _).trans (Dom.of_le (abs_neg _).ge))

end Dissertation.B045.Scale
