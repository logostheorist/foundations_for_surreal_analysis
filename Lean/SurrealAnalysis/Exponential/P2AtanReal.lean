import SurrealAnalysis.Exponential.P2AtanError

/-! Uniform real remainder estimates in the input distance.
All indices will be fixed before applying ordered-field transfer. -/
noncomputable section
namespace Dissertation.Phase2.Compounds.Atan
open Real
variable {K : Type*} [LinearOrderedField K]

def gap (x y : K) := (y-x)/(1+x*y)
def step (x y : K) (n : ℕ) :=
  if x < y then poly (gap x y) (2*(n+1)) else -poly (gap y x) (2*(n+1)+1)

theorem guard {x y : K} (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) (h : x < y) :
    0 < 1+x*y ∧ 0 < gap x y ∧ gap x y ≤ y-x ∧ (y-x)/2 ≤ gap x y ∧ y-x ≤ 1 := by
  have p := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg a.1 b.1)
  have q : x*y ≤ 1 := (mul_le_mul a.2 b.2 b.1 zero_le_one).trans_eq (one_mul _)
  exact ⟨p,div_pos (sub_pos.mpr h) p,div_le_self (sub_nonneg.mpr h.le)
    (le_add_of_nonneg_right (mul_nonneg a.1 b.1)),
    div_le_div_of_nonneg_left (sub_nonneg.mpr h.le) p (by linarith),by linarith [a.1,b.2]⟩

variable {x y z : ℝ}
theorem difference (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) :
    arctan (gap x y) = arctan y - arctan x := by
  have e := arctan_add (show y * -x < 1 from
    (mul_nonpos_of_nonneg_of_nonpos b.1 (neg_nonpos.mpr a.1)).trans_lt zero_lt_one)
  rw [arctan_neg,← sub_eq_add_neg,← sub_eq_add_neg,mul_neg,sub_neg_eq_add,mul_comm y x] at e
  exact e.symm

def N (n : ℕ) := 4*n+7
def C (n : ℕ) : ℝ := 2^N n * (N n : ℝ) * (N n + 2 : ℝ)
theorem Cpos (n : ℕ) : 0 < C n := by unfold C N; positivity

theorem estimate {n m : ℕ} (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) (h : x < y)
    (j : n+1 ≤ 2*m+1) (k : 2*m+1 ≤ N n) :
    (y-x)^N n / C n < err m (gap x y) ∧ err m (gap x y) < (y-x)^(n+1)/(n+1:ℝ) := by
  obtain ⟨_,p,q,r,s⟩ := guard a b h
  obtain ⟨l,u⟩ := error_bounds m p (q.trans s)
  have d := sub_pos.mpr h
  have v : ((2*m+1:ℕ):ℝ) ≤ N n := by exact_mod_cast k
  constructor
  · apply lt_of_le_of_lt _ l
    unfold C
    rw [mul_assoc,← div_div,← div_pow]
    apply (div_le_div_of_nonneg_right ((pow_le_pow_left (by positivity) r _).trans
      (pow_le_pow_of_le_one p.le (q.trans s) k)) (by unfold N; positivity)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul v (by linarith) (by positivity) (by unfold N; positivity))
  apply u.trans_le
  apply (div_le_div_of_nonneg_right ((pow_le_pow_left p.le q _).trans (pow_le_pow_of_le_one d.le s j))
    (by positivity)).trans
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast j)

def loss (x y : ℝ) (n : ℕ) := arctan y - arctan x - step x y n

theorem bounds (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) (ne : x ≠ y) (n : ℕ) :
    |x-y|^N n / C n < loss x y n ∧ loss x y n < |x-y|^(n+1)/(n+1:ℝ) := by
  unfold loss step
  rcases lt_or_gt_of_ne ne with h|h
  · rw [if_pos h,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
    have e := estimate (n := n) (m := 2*(n+1)) a b h (by omega) (by unfold N; omega)
    simpa only [err,difference a b,pow_mul,neg_one_sq,one_pow,one_mul] using e
  rw [if_neg (not_lt.mpr h.le),abs_of_pos (sub_pos.mpr h)]
  have e := estimate (n := n) (m := 2*(n+1)+1) b a h (by omega) (by unfold N; omega)
  rw [err,difference b a,pow_succ ( -1:ℝ),pow_mul,neg_one_sq,one_pow,one_mul] at e
  constructor <;> linarith only [e.1,e.2]

theorem distance (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) : |x-y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩

theorem loss_pos (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) (ne : x ≠ y) (n : ℕ) :
    0 < loss x y n :=
  (div_pos (pow_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) _) (Cpos _)).trans (bounds a b ne n).1

theorem loss_le (a : x ∈ Set.Icc 0 1) (b : y ∈ Set.Icc 0 1) (ne : x ≠ y) (n : ℕ) :
    loss x y n < 1/(n+1:ℝ) :=
  (bounds a b ne n).2.trans_le (div_le_div_of_nonneg_right
    (pow_le_one₀ (abs_nonneg _) (distance a b)) (by positivity))

end Dissertation.Phase2.Compounds.Atan
