import SurrealAnalysis.Runs.Boundary

/-! Extension of a prefix preserves all strict comparisons with its proper ancestors. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length)
namespace Address
variable {a b c : Surreal.{u}}
theorem prefix_lt (h : (word a).Prefix (word b)) (g : (word b).Prefix (word c))
    (l : a < b) : a < c := by
  have s : (word a).len < (word b).len := lt_of_le_of_ne h.1
    (fun e => l.ne (prefix_unique h ⟨le_rfl,fun _ _ => rfl⟩ e))
  have q : (word c).sym (length a) = 2 := by
    rw [← visible h l,Word.sym,Word.sym,if_pos (show length a < (word c).len from
      s.trans_le g.1),if_pos (show length a < (word b).len from s),g.2 (length a) s]
  apply Address.compare.mp
  refine ⟨length a,?_,by rw [stop,q]; decide⟩
  intro i hi
  have p := chain_prefix h g
  rw [Word.sym,Word.sym,if_pos (show i < (word a).len from hi),
    if_pos (show i < (word c).len from hi.trans_le p.1),p.2 _ hi]

theorem prefix_gt (h : (word a).Prefix (word b)) (g : (word b).Prefix (word c))
    (l : b < a) : c < a :=
  neg_lt_neg_iff.mp (prefix_lt (reverse_prefix h) (reverse_prefix g) (neg_lt_neg l))
end Address

namespace Scale
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}

theorem coord_pos (h : d.weak.mem t) (l : 0 < d.coordinate t) :
    0 < t ∧ Dom d.val t := by
  have he := d.nonzero_iff.mp (show coeff t d ≠ 0 from l.ne')
  have r : Dom d.val t := by
    by_contra bad
    apply he
    rw [term,d.strict.trunc_zero bad,d.weak.trunc_zero h,sub_self]
  have nz : t ≠ 0 := by
    rintro rfl
    exact d.strict.zero r
  obtain ⟨f,a,b,c⟩ := first_nonzero nz
  rcases lt_trichotomy d.val f.val with u|u|u
  · exact ((nest u _ h) (by
      have g := f.nonzero_iff.mp a
      by_contra sm
      apply g
      rw [term,f.strict.trunc_zero sm,f.weak.trunc_zero (f.incl _ sm),sub_self])).elim
  · rw [← ext_val u] at c
    exact ⟨c.mp l,r⟩
  · exact (l.ne' (b _ u)).elim

theorem part_bound (d : Scale.{u}) (n : ℕ) :
    (2:Surreal.{u})^n * d.part n = d.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc, two_mul,double_part,ih]

theorem confined (h : ∀ n : ℕ, |z| < d.part n) : d.strict.mem z := by
  rintro ⟨m,u⟩
  rw [abs_of_pos d.pos] at u
  have k : (m : Surreal.{u}) < 2^m := by exact_mod_cast Nat.lt_two_pow m
  exact (not_lt_of_ge u) ((mul_lt_mul_of_pos_right k (d.part_pos m) |>.trans_eq
    (d.part_bound m)) |> lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h m).le (Nat.cast_nonneg m)))

theorem tiny_part (h : d.strict.mem t) (n : ℕ) : |t| < d.part n := by
  have g : |t| < |d.part n| :=
    lt_of_not_ge fun v => h ((d.part_dom n).trans (Dom.of_le v))
  rwa [abs_of_pos (d.part_pos _)] at g

theorem nontiny (p : 0 < t) (a : d.strict.mem t)
    (hz : d.weak.mem z) (l : 0 < d.coordinate z) : t < z := by
  obtain ⟨v,r⟩ := coord_pos hz l
  exact lt_of_not_ge fun g => a (r.trans (Dom.of_le (by
    rw [abs_of_pos v,abs_of_pos p]; exact g)))

theorem grid_interval (d : Scale.{u}) (x : Surreal.{u}) (n : ℕ) (k : ℤ)
    (p : 0 < t) (a : d.strict.mem t) (l : (k:ℝ) < coeff x d * 2^n)
    (u : coeff x d * 2^n < (k:ℝ) + 1) :
    k*d.part n + t < term x d ∧ term x d + t < (k+1:ℤ)*d.part n := by
  have hz : d.coordinate (term x d) = coeff x d := by
    change coeff (term x d) d = _
    rw [term_coeff,if_pos rfl]
  have pos : (0 : ℝ) < 2^n := by positivity
  constructor
  · rw [add_comm,← lt_sub_iff_add_lt]
    apply nontiny p a (d.weak.sub (size_of_term _ _) (grid_weak _ _ _))
    rw [map_sub,hz,sub_pos]
    exact lt_of_mul_lt_mul_right (by rw [grid_coord]; exact l) pos.le
  · rw [add_comm,← lt_sub_iff_add_lt]
    apply nontiny p a (d.weak.sub (grid_weak _ _ _) (size_of_term _ _))
    rw [map_sub,hz,sub_pos]
    exact lt_of_mul_lt_mul_right (by rw [grid_coord,Int.cast_add,Int.cast_one]; exact u) pos.le

theorem nondyadic_bounds (h : (word d.val).Prefix (word t))
    (p : 0 < t) (a : d.strict.mem t) (c : ¬ dyadic (coeff x d)) (n : ℕ) :
    ∃ v, (word v).Prefix (word (d.strict.trunc x)) ∧
      (word (v+d.part n)).Prefix (word (d.strict.trunc x)) ∧
      v < d.strict.trunc x ∧ d.strict.trunc x < v+d.part n := by
  let k := ⌊coeff x d * 2^n⌋
  have l : (k:ℝ) < coeff x d * 2^n := lt_of_le_of_ne (Int.floor_le _) (fun e => c ⟨n,k,e.symm⟩)
  obtain ⟨b,r⟩ := grid_interval d x n k p a l (Int.lt_floor_add_one _)
  have eq : ((k+1 : ℤ) : Surreal.{u})*d.part n = k*d.part n + d.part n := by
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
  rw [eq] at r
  rw [← finish]
  refine ⟨head x d + k*d.part n, (gap_grid x d n k h p a).to_prefix ?_,?_,
      by linarith only [b,p],by linarith only [r,p]⟩
  · rw [abs_lt]; constructor <;> linarith only [b,r,p,d.part_pos n]
  · rw [add_assoc,← eq]
    apply (gap_grid x d n (k+1) h p a).to_prefix
    rw [eq,abs_lt]; constructor <;> linarith only [b,r,p,d.part_pos n]

theorem nondyadic_extension (h : (word d.val).Prefix (word t))
    (p : 0 < t) (a : d.strict.mem t) (c : ¬ dyadic (coeff x d))
    (g : (word (d.strict.trunc x)).Prefix (word y)) :
    d.strict.mem (y-d.strict.trunc x) := by
  apply confined
  intro n
  obtain ⟨v,l,r,u,w⟩ := nondyadic_bounds h p a c n
  rw [abs_lt]
  constructor <;> linarith only [u,w,prefix_lt l g u,prefix_gt r g w]

end Scale
end Dissertation.B045
