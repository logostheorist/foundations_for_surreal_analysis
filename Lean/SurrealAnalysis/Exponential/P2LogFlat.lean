import SurrealAnalysis.Exponential.P2LogProximity

noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta
open scoped Dissertation.Phase2.Cuesta

variable {K : Subfield Surreal.{u}} {y z t : Surreal.{u}}

/-- A finite grid suffices, with mesh below the requested real error. -/
private theorem mesh (h : Match K y z) (ht : t ∈ K) (g : Bounded |z-t|)
    {c : ℝ} (p : 0 < c) : |z-y| < real c := by
  obtain ⟨b,l⟩ := g
  obtain ⟨n,hn⟩ := exists_nat_gt (2/c)
  have np : (0 : ℝ) < n := (by positivity : 0 < 2/c).trans hn
  let r := (n : Surreal.{u})⁻¹
  have kr : r ∈ K := K.inv_mem (natCast_mem K _)
  have er : r = real (n:ℝ)⁻¹ := by rw [map_inv₀,map_natCast]
  have pr : 0 < r := er.symm ▸ real_pos (inv_pos.mpr np)
  have rc : 2*r < real c := by
    rw [er,← map_ofNat real,← map_mul,real_strict.lt_iff_lt,← div_eq_mul_inv,div_lt_iff₀ np,
      mul_comm c]
    exact (div_lt_iff₀ p).mp hn
  obtain ⟨m,hm⟩ := exists_nat_gt (b*n)
  have mr : real.{u} b < m*r := by
    rw [er,← map_natCast real,← map_mul,real_strict.lt_iff_lt,← div_eq_mul_inv,lt_div_iff₀ np]
    exact hm
  have u := abs_lt.mp (l.trans_lt mr)
  let a := t - m*r
  have ka : a ∈ K := K.sub_mem ht (K.mul_mem (natCast_mem K _) kr)
  have grid (j : ℕ) : a + j*r ∈ K := K.add_mem ka (K.mul_mem (natCast_mem K _) kr)
  have grid_step (j : ℕ) (left : a < z) (right : z < a + j*r) :
      ∃ s ∈ K, s < z ∧ z ≤ s+r := by
    induction j with
    | zero => simp at right; exact (left.asymm right).elim
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at right
      rcases lt_or_ge (a+j*r) z with v|v
      · exact ⟨_,grid j,v,right.le⟩
      rcases v.eq_or_lt with e|e
      · cases j with
        | zero => simp at e; exact (left.ne' e).elim
        | succ j =>
          rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at e
          exact ⟨_,grid j,by linarith, e.le⟩
      exact ih e
  obtain ⟨s,k,w,v⟩ := grid_step (m+m) (by unfold a; linarith) (by
    unfold a; rw [Nat.cast_add]; linarith)
  have yl : s ≤ y := le_of_not_gt fun q => w.asymm (h.upper s k q)
  have yr : y ≤ s+r+r := le_of_not_gt fun q =>
    (h.lower _ (K.add_mem (K.add_mem k kr) kr) q).not_le (by linarith)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Match.flat (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y)
    (g : Bounded |z-t|) (k : ℕ) {c : ℝ} (p : 0 < c) :
    |z-y| < |z-t|^k * real c := by
  let a : ℝ := min (1/4) (c / 4^(k+1))
  have pa : 0 < a := lt_min (by norm_num) (by positivity)
  rcases lt_or_ge |z-t| (real a) with l|l
  · have d : |z-t| ≤ 1/4 := by
      have b := l.le.trans (real_strict.monotone (min_le_left _ _))
      rwa [map_div₀,map_one,map_ofNat] at b
    apply (h.iterate k t ht ne d).trans_le
    rw [mul_pow,pow_succ |z-t|,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have m := l.le.trans (real_strict.monotone (min_le_right _ _))
    rw [map_div₀,map_pow,map_ofNat,le_div_iff₀ (by positivity)] at m
    rwa [mul_comm]
  apply (mesh h ht g (show 0 < a^k*c by positivity)).trans_le
  rw [map_mul,map_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left (real_pos pa).le l k) (real_pos p).le

end Dissertation.Phase2.Compounds.Exponential
