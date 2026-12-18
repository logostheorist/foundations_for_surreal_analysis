import SurrealAnalysis.Exponential.P2LogMargins

/-! Infinite displacements require roots of unbounded finite degree.
Repeated square roots of the exponential ratio suffice. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta Finset Dissertation.GuardComparison
open scoped Dissertation.Phase2.Cuesta
variable {K : Subfield Surreal.{u}} {y z t d w a b r : Surreal.{u}}

def Large (d : Surreal.{u}) := ∀ n : ℕ, (n : Surreal) < d

theorem Large.pos (h : Large d) : 0 < d := by simpa using h 0
theorem Large.one (h : Large d) : 1 < d := by simpa using h 1

theorem large_of_factor (g : ¬ Bounded |d|) (hw : w ∈ factors d) : Large d := by
  rcases lt_trichotomy d 0 with h|rfl|h
  · rw [abs_of_neg h] at g
    exact (g (neg_factor (neg_pos.mpr h) (a := w) (by rwa [neg_neg])).1).elim
  · exact (g ⟨0,by simp⟩).elim
  intro n
  exact lt_of_not_ge fun k => g ⟨n,by rw [abs_of_pos h,map_natCast]; exact k⟩

theorem Large.upper (h : Large d) (n : ℕ) : T d n < d^(n+1) := by
  have l : T d n ≤ ∑ _i ∈ range (n+1), d^n := by
    apply sum_le_sum
    intro i hi
    exact (div_le_self (pow_nonneg h.pos.le _) (by exact_mod_cast Nat.factorial_pos i :
      (1 : Surreal.{u}) ≤ (i.factorial : Surreal))).trans
      (pow_le_pow_right₀ h.one.le (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul] at l
  rw [pow_succ,mul_comm]
  exact l.trans_lt (mul_lt_mul_of_pos_right (h _) (pow_pos h.pos n))

theorem Large.growth (h : Large (b-a)) (n : ℕ) : (b-a)^n < candidate b / candidate a := by
  have f := bounds taylor_bounds (sub_pos.mp h.pos).ne (canonical_good taylor_bounds _)
    (canonical_good taylor_bounds _) (in_pos h.pos (n+1))
  rw [mul_comm,← lt_div_iff₀ (exponential.1 a)] at f
  refine lt_trans ?_ f
  unfold T
  apply lt_of_lt_of_le _ (single_le_sum (f := fun i => (b-a)^i / (i.factorial : Surreal))
    (fun i _ => term_pos h.pos.le i) (mem_range.mpr (Nat.lt_succ_self (n+1))))
  dsimp only
  rw [lt_div_iff₀ (by positivity),pow_succ]
  exact mul_lt_mul_of_pos_left (h _) (pow_pos h.pos _)

theorem Match.dyadic (h : Match K y z) (m : r ∈ K) (p : 0 < r) (n : ℕ) :
    ∃ v ∈ K, 0 < v ∧ v^(2^n : ℕ) = r := by
  induction n with
  | zero => exact ⟨_,m,p,by simp⟩
  | succ n ih =>
    obtain ⟨v,k,g,e⟩ := ih
    obtain ⟨q,a⟩ := RootCut.spec g
    exact ⟨_,h.sqrt_mem _ k,q,by rw [pow_succ',pow_mul,a,e]⟩

private theorem exponent (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem jump (h : Match K y z) (l : Large d) (m : candidate b / candidate a ∈ K)
    (hw : w ∈ factors d) (cut : ∀ v ∈ K, b-a < v → d < v) : w < candidate b / candidate a := by
  have big : Large (b-a) := by
    intro n
    by_contra! fail
    have eq := cut (n+1) (K.add_mem (natCast_mem K n) K.one_mem)
      (lt_of_le_of_lt fail (lt_add_one _))
    have k := l (n+1)
    rw [Nat.cast_add,Nat.cast_one] at k
    exact k.asymm eq
  obtain ⟨n,rfl⟩ := pos_factor l.pos hw
  obtain ⟨v,k,p,e⟩ := h.dyadic m (div_pos (exponential.1 _) (exponential.1 _)) n
  have s := big.growth (2^n)
  rw [← e,pow_lt_pow_iff_left big.pos.le p.le (by positivity)] at s
  have q := exponent n
  exact (l.upper n).trans ((pow_le_pow_right₀ l.one.le q).trans_lt
    ((pow_lt_pow_left (cut _ k s) l.pos.le (by positivity : (2^n : ℕ) ≠ 0)).trans_eq e))

theorem Match.left (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y) (bad : z ≠ y)
    (hw : w ∈ factors (z-t)) : candidate t * w < candidate y := by
  by_cases g : Bounded |z-t|
  · exact h.finite_left ht ne bad g hw
  rw [mul_comm,← lt_div_iff₀ (exponential.1 t)]
  exact jump h (large_of_factor g hw) (K.div_mem h.image_mem (h.exp_mem _ ht)) hw
    (fun _ k q => sub_lt_iff_lt_add.mpr (h.upper _ (K.add_mem k ht) (sub_lt_iff_lt_add.mp q)))

theorem Match.right (h : Match K y z) (ht : t ∈ K) (ne : t ≠ y) (bad : z ≠ y)
    (hw : w ∈ factors (t-z)) : candidate y * w < candidate t := by
  by_cases g : Bounded |t-z|
  · exact h.finite_right ht ne bad g hw
  rw [mul_comm,← lt_div_iff₀ (exponential.1 y)]
  exact jump h (large_of_factor g hw) (K.div_mem (h.exp_mem _ ht) h.image_mem) hw
    (fun _ k q => sub_lt_comm.mp (h.lower _ (K.sub_mem ht k) (sub_lt_comm.mp q)))

end Dissertation.Phase2.Compounds.Exponential
