import SurrealAnalysis.Exponential.P2ExpGrowth

/-! Bounds on the two sides of the omega cut before exponentiating.
The comparison uses the scale identity only at simpler positive inputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B047 Dissertation.B045 Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview
open Dissertation.GuardComparison Finset Cuesta Signs.Growth
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "W" => omegaMap
variable {x y z a b w : Surreal.{u}}

theorem large_gap (p : 0 < a) (h : ¬ Dom (W a) z) :
    ¬ Dom (W a - z) 1 := by
  intro t
  have u : Dom (W a) 1 ∨ Dom (W a) z := by
    rw [← sub_add_cancel (W a) z]
    rcases Dom.total 1 z with r|r
    · exact .inr ((t.trans r).add (Dom.refl _))
    exact .inl (t.add r)
  exact u.elim (fun m => no_omega_dom p (by rwa [om_zero])) h

theorem lower_size (p : 0 < a) (m : z ∈ (omegaSides (canonical a)).L) :
    0 ≤ z ∧ ¬ Dom (W a) z := by
  rcases m with rfl|⟨x,l,n,rfl⟩
  · exact ⟨le_rfl,fun t => no_omega_dom p (t.trans (Dom.zero _))⟩
  have v : Dom (W x * n) (W x) := by
    refine ⟨n,?_⟩
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:Surreal.{u}) ≤ ↑n),mul_comm]
  exact ⟨mul_nonneg (omega_pos _).le (Nat.cast_nonneg _),
    fun t => no_omega_dom l.2 (t.trans v)⟩

theorem upper_size (p : 0 < a) (m : z ∈ (omegaSides (canonical a)).R) :
    ¬ Dom (z-W a) 1 := by
  obtain ⟨x,l,n,rfl⟩ := m
  have t : Dom (W x) (W x / 2^n) := by
    refine ⟨2^n,?_⟩
    rw [Nat.cast_pow,Nat.cast_ofNat,abs_of_pos (omega_pos _),
      abs_of_pos (div_pos (omega_pos _) (by positivity)),mul_div_cancel₀ _ (by positivity)]
  intro q
  have h : Dom 1 (W a) := by rw [← om_zero]; exact omega_dom.mpr p.le
  have u := (q.trans h).add (Dom.refl _)
  rw [sub_add_cancel] at u
  exact no_omega_dom l.2 (t.trans u)

theorem lower_square (ih : ScalesBefore a)
    (m : z ∈ (omegaSides (canonical a)).L) : E z ^ 2 < W (W (g a)) := by
  rcases m with rfl|⟨x,l,n,rfl⟩
  · rw [at_zero,one_pow,← om_zero]
    exact om_strict (omega_pos _)
  rw [← exp_multiple,mul_assoc,← Nat.cast_mul]
  by_cases q : 0 < x
  · rw [exp_multiple,ih _ l.1 q,← omega_nsmul,nsmul_eq_mul,mul_comm]
    exact om_strict (omega_multiple_lt (g_strict q l.2) _)
  have t : W x ≤ 1 := (om_strict.monotone (le_of_not_gt q)).trans_eq om_zero
  have u := exponential.2.1.monotone (mul_le_mul_of_nonneg_right t
    (Nat.cast_nonneg (n*2)))
  rw [one_mul,← map_natCast real,on_real,map_natCast] at u
  apply u.trans_lt
  by_contra! v
  exact no_omega_dom (omega_pos (g a)) ((posDom (omega_pos _).le v).trans
    (by rw [om_zero]; exact real_dom _))

theorem upper_square (p : 0 < a) (ih : ScalesBefore a)
    (m : z ∈ (omegaSides (canonical a)).R) : W (W (g a)) ^ 2 < E z := by
  obtain ⟨x,l,n,rfl⟩ := m
  by_contra! u
  have j := pow_le_pow_left (exponential.1 _).le u (2^n)
  rw [← exp_multiple,Nat.cast_pow,Nat.cast_ofNat,div_mul_cancel₀ _ (by positivity),
    ih _ l.1 (p.trans l.2),← pow_mul,← omega_nsmul,nsmul_eq_mul,mul_comm] at j
  exact (om_strict (omega_multiple_lt (g_strict p l.2) (2*2^n))).not_le j

theorem lower_factor (p : 0 < a) (m : z ∈ (omegaSides (canonical a)).L)
    (h : w ∈ factors (W a-z)) : w ^ 2 < W (W (g a)) := by
  obtain ⟨l,k⟩ := lower_size p m
  have q := large_factor_positive (large_gap p k) h
  obtain ⟨n,rfl⟩ := pos_factor q h
  have u := (T_le q.le (sub_le_self _ l) n).trans_lt (taylor_ceiling p n)
  apply lt_of_le_of_lt (pow_le_pow_left h.1.le u.le 2)
  rw [← omega_nsmul,← mul_nsmul,nsmul_eq_mul,mul_comm]
  exact om_strict (g_growth p _)

theorem upper_factor (p : 0 < a) (m : z ∈ (omegaSides (canonical a)).R)
    (h : w ∈ factors (z-W a)) : w ^ 2 < E z := by
  have u := (omega_canonical a).1.2 _ m
  have v : 0 < z/2 := half_pos ((omega_pos a).trans u)
  obtain ⟨b,t,k⟩ := large_factor_compare (upper_size p m)
    (y := z/2) (by linarith only [omega_pos a]) h
  have j := step_exp v.ne b (by rwa [sub_zero])
  rw [at_zero,one_mul] at j
  have l := pow_lt_pow_left (k.trans_lt j) h.1.le (by decide : (2:ℕ) ≠ 0)
  rwa [sq (E _),← addition,add_halves] at l

end Dissertation.Phase2.Compounds.Exponential
