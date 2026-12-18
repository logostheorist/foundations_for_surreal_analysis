import SurrealAnalysis.Paths.P2BMAnalysis

/-! B233. Find a constant in a translated interval. A preimage is
needed only for the chosen target. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue

variable {D : Surreal.{u} → Surreal.{u}} (h : Derivation D)
theorem below_larger (x : Surreal.{u}) (v w : ℝ) (i : Infinitesimal (x-real v))
    (g : v < w) : x < real w := by
  obtain ⟨k,hk⟩ := exists_nat_gt (w-v)⁻¹
  have pos := sub_pos.mpr g
  rw [← one_div,div_lt_iff₀ pos] at hk
  have a' := real_strict.{u} hk
  simp only [map_one,map_mul,map_sub,map_natCast] at a'
  have lt := infinitesimal_iff.mp i k
  by_contra! ge
  have z := mul_le_mul_of_nonneg_left
    ((sub_le_sub_right ge (real v)).trans (le_abs_self _)) (Nat.cast_nonneg (α := Surreal.{u}) k)
  exact lt.not_le (a'.le.trans z)

include h

theorem Derivation.zero : D 0 = 0 := (h.kernel _).mpr ⟨0,map_zero _⟩

theorem Derivation.neg (x : Surreal.{u}) : D (-x) = -D x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add,neg_add_cancel,h.zero]

theorem Derivation.sub (x y : Surreal.{u}) : D (x-y) = D x - D y := by
  rw [sub_eq_add_neg,h.add,h.neg,sub_eq_add_neg]

theorem Derivation.tiny {x : Surreal.{u}} (p : 0 < x) (q : Infinitesimal x) :
    D x < 0 := by
  have l : 0 < D x⁻¹ := h.pos (fun n => by
    rw [← one_div,lt_div_iff₀ p]
    simpa only [abs_of_pos p] using infinitesimal_iff.mp q n)
  have a := h.leibniz x x⁻¹
  rw [mul_inv_cancel₀ p.ne',(h.kernel 1).mpr ⟨1,map_one _⟩] at a
  by_contra! t
  exact (add_pos_of_pos_of_nonneg (mul_pos p l) (mul_nonneg (inv_pos.mpr p).le t)).ne a

theorem Derivation.above_constant {x : Surreal.{u}} (p : D x < 0)
    (q : Dom x 1) : ∃ r : ℝ, real r < x ∧ Infinitesimal (x-real r) := by
  obtain ⟨_,u,t⟩ := decomposition x
  have z := unitScale.weak.trunc_zero (x := x) (by
    change Dom x unitScale.val
    rwa [unit_val])
  rw [z,zero_add] at t
  have b : Infinitesimal (x-real (Scale.coeff x unitScale)) := by
    rwa [show x-real (Scale.coeff x unitScale) = x-unitScale.strict.trunc x from
      sub_eq_iff_eq_add'.mpr t]
  refine ⟨_,?_,b⟩
  by_contra! e
  have r : D (real (Scale.coeff x unitScale)) = 0 := (h.kernel _).mpr ⟨_,rfl⟩
  rcases e.eq_or_lt with l|l
  · exact p.ne (congrArg D l |>.trans r)
  have a := h.tiny (sub_pos.mpr l) (by rw [← neg_sub]; exact infinitesimal_neg b)
  rw [h.sub,r,zero_sub] at a
  exact a.not_le (neg_nonneg.mpr p.le)

theorem Derivation.real_between {a b : Surreal.{u}} (l : a < b)
    (p : D a < 0) (q : 0 < D b) : ∃ r : ℝ, a < real r ∧ real r < b := by
  have q' : D (-b) < 0 := by rw [h.neg]; exact neg_lt_zero.mpr q
  have bound (x : Surreal.{u}) (k : D x < 0) : ∃ n : ℕ, x ≤ n := by
    by_contra! g
    exact k.not_le (h.pos g).le
  obtain ⟨n,t⟩ := bound a p
  obtain ⟨m,u⟩ := bound _ q'
  by_cases w : a < -(m : Surreal)-1
  · exact ⟨-(m : ℝ)-1,by simpa using w,by simp; linarith⟩
  by_cases j : (n : Surreal)+1 < b
  · exact ⟨(n : ℝ)+1,by simp; linarith,by simpa using j⟩
  obtain ⟨r,ar,ir⟩ := h.above_constant p (by
    refine ⟨n+m+1,?_⟩
    rw [abs_one,mul_one,abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := Surreal.{u}) n,Nat.cast_nonneg (α := Surreal.{u}) m])
  obtain ⟨s,bs,is⟩ := h.above_constant q' (by
    refine ⟨n+m+1,?_⟩
    rw [abs_one,mul_one,abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := Surreal.{u}) n,Nat.cast_nonneg (α := Surreal.{u}) m])
  have f := below_larger.{u}
  have lt : r < -s := real_strict.lt_iff_lt.mp (by rw [map_neg]; linarith)
  obtain ⟨c,rc,cs⟩ := exists_between lt
  have a' := f (-b) s (-c) is (by linarith)
  rw [map_neg] at a'
  exact ⟨c,f _ _ _ ir rc,neg_lt_neg_iff.mp a'⟩

theorem Derivation.intermediate {a b d : Surreal.{u}} (l : a < b)
    (p : D a < d) (q : d < D b) (hit : d ∈ Set.range D) :
    ∃ c, a < c ∧ c < b ∧ D c = d := by
  obtain ⟨y,rfl⟩ := hit
  obtain ⟨r,m,n⟩ := h.real_between (sub_lt_sub_right l y)
    (by rw [h.sub]; exact sub_neg.mpr p) (by rw [h.sub]; exact sub_pos.mpr q)
  exact ⟨real r+y,sub_lt_iff_lt_add.mp m,lt_sub_iff_add_lt.mp n,
    by rw [h.add,(h.kernel _).mpr ⟨r,rfl⟩,zero_add]⟩


theorem Derivation.intermediate_down {a b d : Surreal.{u}} (l : a < b)
    (p : d < D a) (q : D b < d) (hit : d ∈ Set.range D) :
    ∃ c, a < c ∧ c < b ∧ D c = d := by
  obtain ⟨y,rfl⟩ := hit
  have t : D (y-a) < 0 := by rw [h.sub]; exact sub_neg.mpr p
  have u : D (b-y) < 0 := by rw [h.sub]; exact sub_neg.mpr q
  have bound (x : Surreal.{u}) (k : D x < 0) : ∃ n : ℕ, x ≤ n := by
    by_contra! g
    exact k.not_le (h.pos g).le
  obtain ⟨n,v⟩ := bound _ t
  obtain ⟨m,w⟩ := bound _ u
  obtain ⟨r,ar,ir⟩ := h.above_constant t (by
    refine ⟨n+m+1,?_⟩
    rw [abs_one,mul_one,abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := Surreal.{u}) n,Nat.cast_nonneg (α := Surreal.{u}) m])
  obtain ⟨s,bs,is⟩ := h.above_constant u (by
    refine ⟨n+m+1,?_⟩
    rw [abs_one,mul_one,abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := Surreal.{u}) n,Nat.cast_nonneg (α := Surreal.{u}) m])
  have lt : -r ≤ s := by
    by_contra! g
    obtain ⟨c,sc,cr⟩ := exists_between g
    have f := below_larger _ _ c is sc
    have j := below_larger _ _ (-c) ir (by linarith)
    rw [map_neg] at j
    linarith
  have z := real_strict.{u}.monotone lt
  rw [map_neg] at z
  exact ⟨real s+y,by linarith,by linarith,by rw [h.add,(h.kernel _).mpr ⟨s,rfl⟩,zero_add]⟩

theorem Derivation.tiny_bound {x t : Surreal.{u}} (a : 0 < t) (b : Infinitesimal t)
    (l : |x| < t) : |D x| < -D t := by
  have i : Infinitesimal x := infinitesimal_iff.mpr (fun n =>
    (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _)).trans_lt
      (by simpa only [abs_of_pos a] using infinitesimal_iff.mp b n))
  obtain ⟨u,v⟩ := abs_lt.mp l
  have c := h.tiny (sub_pos.mpr v)
    (show Infinitesimal (t-x) by rw [sub_eq_add_neg]; exact infinitesimal_add b (infinitesimal_neg i))
  have d := h.tiny (neg_lt_iff_pos_add.mp u) (infinitesimal_add i b)
  rw [h.sub] at c
  rw [h.add] at d
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- Uniform continuity follows already from additivity, the product rule
and the H-field sign rule, without assuming smallness of the derivation. -/
theorem Derivation.uniform (w : Surreal.{u}) (p : ∀ n : ℕ, (n : Surreal) < w)
    (ε : Surreal.{u}) (e : 0 < ε) :
    ∃ δ > 0, ∀ x y : Surreal.{u}, |x-y| < δ → |D x-D y| < ε := by
  have pw : 0 < w := by simpa using p 0
  have q := inv_pos.mpr pw
  have i : Infinitesimal w⁻¹ := infinitesimal_iff.mpr (fun n => by
    rw [abs_of_pos q,← div_eq_mul_inv,div_lt_one pw]; exact p n)
  have b := neg_pos.mpr (h.tiny q i)
  obtain ⟨t,r,lt⟩ := exists_between (lt_min q (div_pos e (mul_pos zero_lt_two b)))
  have k := lt_min_iff.mp lt
  have j : Infinitesimal t := infinitesimal_iff.mpr (fun n => by
    rw [abs_of_pos r]
    exact (mul_le_mul_of_nonneg_left k.1.le (Nat.cast_nonneg _)).trans_lt
      (by simpa only [abs_of_pos q] using infinitesimal_iff.mp i n))
  have s : t*t < t := mul_lt_of_lt_one_right r (by
    simpa only [Nat.cast_one,one_mul,abs_of_pos r] using infinitesimal_iff.mp j 1)
  have jj : Infinitesimal (t*t) := infinitesimal_iff.mpr (fun n => by
    rw [abs_of_pos (mul_pos r r)]
    exact (mul_le_mul_of_nonneg_left s.le (Nat.cast_nonneg _)).trans_lt
      (by simpa only [abs_of_pos r] using infinitesimal_iff.mp j n))
  refine ⟨t*t,mul_pos r r,fun x y l => ?_⟩
  rw [← h.sub]
  apply (h.tiny_bound (mul_pos r r) jj l).trans
  have c := h.tiny_bound (x := t) q i (by rw [abs_of_pos r]; exact k.1)
  have d := (lt_div_iff₀ (mul_pos zero_lt_two b)).mp k.2
  rw [h.leibniz]
  nlinarith [mul_lt_mul_of_pos_left ((neg_le_abs _).trans_lt c) r]
end Dissertation.Phase2.Paths
