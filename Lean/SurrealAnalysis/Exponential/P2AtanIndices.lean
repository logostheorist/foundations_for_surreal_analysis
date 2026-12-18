import SurrealAnalysis.Exponential.P2AtanReal

noncomputable section
namespace Dissertation.Phase2.Compounds.Atan
open Real
variable {x y z s t : ℝ}

theorem refinement (n : ℕ) : ∃ m : ℕ, ∀ k ≥ m, ∀ {x y s t : ℝ},
    x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    x ≠ y → s ≠ t → |x-y| ≤ 2*|s-t| → 2 * loss x y k < loss s t n := by
  obtain ⟨m,p⟩ := exists_nat_gt (2*2^N n*C n)
  refine ⟨max m (N n),?_⟩
  intro k g x y s t a b c d e f l
  have q : 2*2^N n*C n ≤ (k:ℝ)+1 :=
    p.le.trans ((Nat.cast_le.mpr (le_trans (le_max_left _ _) g)).trans (by linarith))
  have r : |x-y|^(k+1) ≤ 2^N n * |s-t|^N n := by
    rw [← mul_pow]
    exact (pow_le_pow_of_le_one (abs_nonneg _) (distance a b)
      ((le_max_right _ _).trans (g.trans (Nat.le_succ _)))).trans
      (pow_le_pow_left (abs_nonneg _) l _)
  refine (mul_lt_mul_of_pos_left (bounds a b e k).2 (by norm_num : (0:ℝ) < 2)).trans
    (lt_of_le_of_lt ?_ (bounds c d f n).1)
  rw [← mul_div_assoc,div_le_div₀ (by positivity) (Cpos _)]
  have w := mul_le_mul_of_nonneg_left q (pow_nonneg (abs_nonneg (s-t)) (N n))
  linarith only [w,mul_le_mul_of_nonneg_right r (Cpos n).le]

theorem split (n : ℕ) : ∃ m : ℕ, ∀ {x y z : ℝ},
    x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    (x < y ∧ y < z ∨ z < y ∧ y < x) → step x z n ≤ step x y m + step y z m := by
  obtain ⟨m,h⟩ := refinement n
  refine ⟨m,?_⟩
  intro x y z a b c p
  obtain ⟨u,v,w,l,r⟩ : x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ |x-y| ≤ 2*|x-z| ∧ |y-z| ≤ 2*|x-z| := by
    rcases p with ⟨l,r⟩|⟨l,r⟩
    · rw [abs_of_neg (sub_neg.mpr l),abs_of_neg (sub_neg.mpr r),abs_of_neg (sub_neg.mpr (l.trans r))]
      exact ⟨l.ne,r.ne,(l.trans r).ne,by linarith,by linarith⟩
    rw [abs_of_pos (sub_pos.mpr r),abs_of_pos (sub_pos.mpr l),abs_of_pos (sub_pos.mpr (l.trans r))]
    exact ⟨r.ne',l.ne',(l.trans r).ne',by linarith,by linarith⟩
  have g := h m le_rfl a b a c u w l
  have k := h m le_rfl b c a c v w r
  unfold loss at g k
  linarith only [g,k]

theorem merge (n m : ℕ) : ∃ k : ℕ, ∀ {x y z : ℝ},
    x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    x ≠ y → y ≠ z → x ≠ z → step x y n + step y z m ≤ step x z k := by
  obtain ⟨i,l⟩ := refinement n
  obtain ⟨j,r⟩ := refinement m
  refine ⟨max i j,?_⟩
  intro x y z a b c p q w
  have g := abs_sub_le x y z
  have u := loss_pos a b p n
  have v := loss_pos b c q m
  unfold loss at u v
  rcases le_total |x-y| |y-z| with t|t
  · have s := r _ (le_max_right i j) a c b c w q (by linarith)
    unfold loss at s
    linarith only [s,u,v]
  have s := l _ (le_max_left i j) a c a b w p (by linarith)
  unfold loss at s
  linarith only [s,u,v]

end Dissertation.Phase2.Compounds.Atan
