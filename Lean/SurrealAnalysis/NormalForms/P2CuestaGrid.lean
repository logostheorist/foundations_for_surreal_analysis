import SurrealAnalysis.NormalForms.P2CuestaReal
import SurrealAnalysis.NormalForms.P2CuestaFacts

/-! §2.3. The scaled dyadic intervals in the real simplicity order. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B025 Dissertation.SurdReview Dissertation.Phase2.NormalForm
variable {x y z t : Surreal.{u}} {a b c : ℝ} {n : ℕ} {k : ℤ}

theorem scaled_dom (e : Scale.{u}) (h : a ≠ 0) : Dom e.val (e.val * real a) := by
  rw [← pure_eq,← pure_term]
  exact Scale.term_dom (e.nonzero_iff.mp (by rw [pure_coeff,if_pos rfl]; exact h))

theorem scaled_pos (e : Scale.{u}) (p : 0 < a) : 0 < e.val * real a :=
  mul_pos e.pos ((map_zero real).symm.trans_lt (real_strict p))

theorem grid_part (e : Scale.{u}) (n : ℕ) : e.part n = e.val * real (1/2^n) := by
  rw [dyadic_eq_grid e (n := n) (k := 1) (by simp),Int.cast_one,one_mul]

theorem real_abs (a : ℝ) : (real |a| : Surreal.{u}) = |real a| := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg ((map_zero real).symm.le.trans (real_strict.monotone h))]
  · rw [abs_of_nonpos h,map_neg,abs_of_nonpos ((real_strict.monotone h).trans (map_zero real).le)]

theorem dyadic_prefix (e : Scale.{u}) (h : a*2^n = (k:ℝ)) (l : |b-a| < 1/2^n) :
    Extends (e.val * real a) (e.val * real b) := by
  have g : e.part n - |e.val * real b - e.val * real a| = e.val * real (1/2^n - |b-a|) := by
    rw [grid_part,← mul_sub,abs_mul,abs_of_pos e.pos,map_sub,real_abs,map_sub,mul_sub]
  have v := sub_pos.mpr l
  rw [dyadic_eq_grid e h]
  apply Scale.grid_prefix
  · rw [← dyadic_eq_grid e h,← sub_pos,g]
    exact scaled_pos e v
  · rw [← dyadic_eq_grid e h,g]
    exact scaled_dom e v.ne'

theorem prefix_lower (h : Prior x y) (l : x < y) (p : Extends y z) : x < z :=
  (canonical_interval.mpr p).1 x ⟨h,l⟩

theorem prefix_upper (h : Prior x y) (l : y < x) (p : Extends y z) : z < x :=
  (canonical_interval.mpr p).2 x ⟨h,l⟩

theorem lower_integer (n : ℕ) : Prior (real.{u} n) (real (↑n+1)) := by
  have h := Scale.increment unitScale.{u} n
  rw [unit_val,mul_one,mul_one,Nat.cast_succ] at h
  rw [map_add,map_natCast,map_one]
  exact ⟨h,(lt_add_one _).ne⟩

theorem nat_scale_prefix (e : Scale.{u}) (n m : ℕ) (h : n ≤ m) :
    Extends (e.val * real n) (e.val * real m) := by
  rw [map_natCast,map_natCast,mul_comm,mul_comm e.val]
  induction m, h using Nat.le_induction with
  | base => exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ m _ ih => exact chain_prefix ih (e.increment m)

theorem nonnegative_integer (e : Scale.{u}) (n : ℕ)
    (h : Extends (real.{u} n) (real b)) : Extends (e.val * real n) (e.val * real b) := by
  rcases le_or_gt (n:ℝ) b with l|l
  · obtain ⟨m,hm⟩ := exists_nat_gt b
    have g := nat_scale_prefix e n m (Nat.cast_le.mp (l.trans hm.le))
    have r : e.val * real n ≤ e.val * real b :=
      mul_le_mul_of_nonneg_left (real_strict.monotone l) e.pos.le
    have u : e.val * real b ≤ e.val * real m :=
      mul_le_mul_of_nonneg_left (real_strict.monotone hm.le) e.pos.le
    exact min_prefix (.inl ⟨le_rfl,r,fun _ h k => (min_left g (r.trans u)).2.2 _ h (k.trans u)⟩)
  · cases n with
    | zero =>
      rw [Nat.cast_zero,map_zero,mul_zero]
      exact ⟨by change Dissertation.B060.length (0 : Surreal.{u}) ≤ _
                rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _,by
                intro i hi
                change i < Dissertation.B060.length (0 : Surreal.{u}) at hi
                rw [Dissertation.B060.length_zero] at hi
                exact (Ordinal.not_lt_zero _ hi).elim⟩
    | succ n =>
      rw [Nat.cast_succ] at h l ⊢
      have v := prefix_lower (lower_integer n) (real_strict (lt_add_one _)) h
      have k := real_strict.lt_iff_lt.mp v
      apply dyadic_prefix e (n := 0) (k := (n:ℤ)+1) (by simp)
      rw [abs_lt,pow_zero,div_one]
      constructor <;> linarith

theorem integer_prefix (e : Scale.{u}) (k : ℤ)
    (h : Extends (real.{u} k) (real b)) : Extends (e.val * real k) (e.val * real b) := by
  rcases le_total 0 k with l|l
  · lift k to ℕ using l
    rw [Int.cast_natCast] at h ⊢
    exact nonnegative_integer e k h
  have h' : Extends (real.{u} ((-k:ℤ):ℝ)) (real (-b)) := by
    rw [Int.cast_neg,map_neg,map_neg]
    exact reverse_prefix h
  obtain ⟨m,hm⟩ : ∃ m : ℕ, -k = m := ⟨(-k).toNat,(Int.toNat_of_nonneg (neg_nonneg.mpr l)).symm⟩
  rw [hm,Int.cast_natCast] at h'
  have a := reverse_prefix (nonnegative_integer e m h')
  rw [← Int.cast_natCast,← hm,Int.cast_neg,map_neg,map_neg,mul_neg,mul_neg,neg_neg,neg_neg] at a
  exact a

theorem scaled_dyadic (e : Scale.{u}) (w : a*2^n = (k:ℝ))
    (h : Extends (real.{u} a) (real b)) : Extends (e.val * real a) (e.val * real b) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero,mul_one] at w
    subst a
    exact integer_prefix e k h
  | succ n ih =>
    rcases show k = 2 * (k/2) ∨ k = 2*(k/2)+1 by omega with m|m
    · rw [pow_succ,m,Int.cast_mul,Int.cast_ofNat] at w
      exact ih (k := k/2) (by linarith)
    let δ : ℝ := 1/2^(n+1)
    have p : 0 < δ := by unfold δ; positivity
    have s : δ * 2^(n+1) = 1 := by unfold δ; field_simp
    have r : δ < 1/2^n := by
      have : 0 < (2:ℝ)^n := by positivity
      rw [lt_div_iff₀ this]
      rw [pow_succ] at s
      linarith
    have lo : (a-δ)*2^n = ((k/2 : ℤ):ℝ) := by
      rw [m,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,pow_succ] at w
      rw [pow_succ] at s
      linarith
    have hi : (a+δ)*2^n = ((k/2+1 : ℤ):ℝ) := by
      rw [Int.cast_add,Int.cast_one]
      rw [pow_succ] at s
      linarith
    have lp := dyadic_prefix unitScale.{u} lo (b := a) (by rw [sub_sub_cancel,abs_of_pos p]; exact r)
    have up := dyadic_prefix unitScale.{u} hi (b := a) (by rw [abs_sub_comm,add_sub_cancel_left,abs_of_pos p]; exact r)
    rw [unit_val,one_mul,one_mul] at lp up
    have l := real_strict.{u} (sub_lt_self a p)
    have u := real_strict.{u} (lt_add_of_pos_right a p)
    have f := real_strict.lt_iff_lt.mp (prefix_lower ⟨lp,l.ne⟩ l h)
    have g := real_strict.lt_iff_lt.mp (prefix_upper ⟨up,u.ne'⟩ u h)
    exact dyadic_prefix e w (show |b-a| < δ from abs_lt.mpr ⟨by linarith,by linarith⟩)

end Dissertation.Phase2.Cuesta
