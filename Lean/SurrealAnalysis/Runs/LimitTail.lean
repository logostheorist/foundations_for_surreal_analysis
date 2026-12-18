import SurrealAnalysis.Runs.CoefficientTail

/-! Nested dyadic intervals reach both signs cofinally in the coefficient
tail. Simplicity at the strict cut is essential to cofinality. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length)
namespace Address
variable {y z x : Surreal.{u}} {i : Ordinal.{u}}

theorem day (x : Surreal.{u}) (hi : i ≤ length x) :
    ∃ y, length y = i ∧ (word y).Prefix (word x) := by
  obtain ⟨y,e,f⟩ := realise_prefix (word x) i hi
  refine ⟨y,e,e.le.trans hi,?_⟩
  intro j hj
  have h := f j (hj.trans_eq e)
  rw [Word.sym,Word.sym,if_pos hj,if_pos (show j < (word x).len from
    (hj.trans_eq e).trans_le hi)] at h
  cases t : (word y).plus j <;> cases u : (word x).plus j <;> simp_all

end Address
namespace Scale
variable {x y z : Surreal.{u}} {e : Scale.{u}} {i : Ordinal.{u}}

theorem bracket (h : ¬dyadic (coeff x e)) (n : ℕ) :
    ∃ k : ℤ, let a := (k:Surreal.{u}) * e.part n
             let b := ((k+1:ℤ):Surreal.{u}) * e.part n
             a < term x e ∧ term x e < b ∧
             (word a).Prefix (word (term x e)) ∧ (word b).Prefix (word (term x e)) := by
  let k := ⌊coeff x e * 2^n⌋
  have l : (k:ℝ) < coeff x e * 2^n := lt_of_le_of_ne (Int.floor_le _) (fun g => h ⟨n,k,g.symm⟩)
  have r : coeff x e * 2^n < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hz : e.coordinate (term x e) = coeff x e := by
    change coeff (term x e) e = _
    rw [term_coeff,if_pos rfl]
  have pos : (0 : ℝ) < 2^n := by positivity
  obtain ⟨a,u⟩ := coord_pos (e.weak.sub (size_of_term x e) (grid_weak e n k)) (by
    rw [map_sub,hz,sub_pos]
    exact lt_of_mul_lt_mul_right (by rw [grid_coord]; exact l) pos.le)
  obtain ⟨b,v⟩ := coord_pos (e.weak.sub (grid_weak e n (k+1)) (size_of_term x e)) (by
    rw [map_sub,hz,sub_pos]
    exact lt_of_mul_lt_mul_right (by rw [grid_coord,Int.cast_add,Int.cast_one]; exact r) pos.le)
  have eq : ((k+1:ℤ):Surreal.{u}) * e.part n = k*e.part n+e.part n := by
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
  refine ⟨k,sub_pos.mp a,sub_pos.mp b,grid_prefix e n k ?_ ?_,grid_prefix e n (k+1) ?_ ?_⟩
  · rw [abs_of_pos a]; linarith only [eq,b]
  · rwa [abs_of_pos a,show e.part n - (term x e-k*e.part n) =
        ((k+1:ℤ):Surreal.{u})*e.part n-term x e by linarith only [eq]]
  · rw [abs_sub_comm,abs_of_pos b]; linarith only [eq,a]
  · rwa [abs_sub_comm,abs_of_pos b,show e.part n -
        (((k+1:ℤ):Surreal.{u})*e.part n-term x e) = term x e-k*e.part n by linarith only [eq]]

theorem dominates_nonzero (g : e.strict.Simple y) (h : y ≠ 0) : Dom e.val y :=
  by_contra fun v => h ((e.strict.same g).symm.trans (e.strict.trunc_zero v))

theorem inside_grid (k : ℤ) (n : ℕ) (g : e.strict.Simple y)
    (l : k*e.part n < y) (r : y < ((k+1:ℤ):Surreal.{u})*e.part n) :
    (word (k*e.part n)).Prefix (word y) ∧
    (word (((k+1:ℤ):Surreal.{u})*e.part n)).Prefix (word y) := by
  have eq : ((k+1:ℤ):Surreal.{u}) * e.part n = k*e.part n+e.part n := by
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
  have u := dominates_nonzero (e.strict.simple_sum g (e.strict.simple_neg (e.simple_int n k)))
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr l.ne')
  have v := dominates_nonzero (e.strict.simple_sum (e.simple_int n (k+1)) (e.strict.simple_neg g))
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr r.ne')
  rw [← sub_eq_add_neg] at u v
  refine ⟨grid_prefix e n k ?_ ?_,grid_prefix e n (k+1) ?_ ?_⟩
  · rw [abs_of_pos (sub_pos.mpr l)]; linarith only [eq,r]
  · rwa [abs_of_pos (sub_pos.mpr l),show e.part n - (y-k*e.part n) =
        ((k+1:ℤ):Surreal.{u})*e.part n-y by linarith only [eq]]
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr r)]; linarith only [eq,l]
  · rwa [abs_sub_comm,abs_of_pos (sub_pos.mpr r),show e.part n -
        (((k+1:ℤ):Surreal.{u})*e.part n-y) = y-k*e.part n by linarith only [eq]]

theorem bracketing_paths (h : e ∈ active x) (c : ¬dyadic (coeff x e))
    (hi : i < length (e.strict.trunc x)) (N : ℕ) :
    ∃ a b, Path (unitPoint x e) a ∧ Path (unitPoint x e) b ∧
      (word a).Prefix (word (e.strict.trunc x)) ∧
      (word b).Prefix (word (e.strict.trunc x)) ∧
      a < e.strict.trunc x ∧ e.strict.trunc x < b ∧
      (i < length a ∨ i < length b) ∧ b-a ≤ e.part N ∧
      ∃ (n : ℕ) (k : ℤ), a = head x e + k*e.part n ∧ b = head x e + ((k+1:ℤ):Surreal.{u})*e.part n := by
  obtain ⟨y,ey,py⟩ := day _ hi.le
  have u : ¬ e.strict.mem (y-e.strict.trunc x) :=
    fun g => (not_le_of_gt hi) ((e.strict.simple x _ g).trans_eq ey)
  have v : ¬ e.strict.mem (term x e) := fun g => h (eq_zero_of_small g)
  have r : ∃ n, e.part n ≤ |y-e.strict.trunc x| ∧ e.part n ≤ |term x e| ∧ e.part n ≤ e.part N := by
    have d : StrictAnti e.part := strictAnti_nat_of_succ_lt fun n => by
      linarith only [e.double_part n,e.part_pos (n+1)]
    obtain ⟨m,j⟩ := not_forall.mp (mt confined u)
    obtain ⟨n,k⟩ := not_forall.mp (mt confined v)
    exact ⟨max (max m n) N,(d.antitone ((le_max_left _ _).trans (le_max_left _ _))).trans (le_of_not_gt j),
      (d.antitone ((le_max_right _ _).trans (le_max_left _ _))).trans (le_of_not_gt k),
      d.antitone (le_max_right _ _)⟩
  obtain ⟨n,ly,lt,small⟩ := r
  obtain ⟨k,l,r,a,b⟩ := bracket c n
  let A := (k:Surreal.{u})*e.part n
  let B := ((k+1:ℤ):Surreal.{u})*e.part n
  have eq : B = A+e.part n := by unfold A B; rw [Int.cast_add,Int.cast_one,add_mul,one_mul]
  change A < term x e at l
  change term x e < B at r
  have ht (t : Surreal.{u}) (f : A ≤ t) (g : t ≤ B) :
      t ≠ 0 ∧ orient (term x e) e.val = orient t e.val := by
    unfold orient
    rcases lt_or_gt_of_ne (show term x e ≠ 0 from h) with j|j
    · rw [abs_of_neg j] at lt
      have u : t < 0 := by linarith
      rw [if_neg (not_lt.mpr j.le),if_neg (not_lt.mpr u.le)]
      exact ⟨u.ne,rfl⟩
    · rw [abs_of_pos j] at lt
      have u : 0 < t := by linarith
      rw [if_pos j,if_pos u]
      exact ⟨u.ne',rfl⟩
  have hp : e.weak.Simple (head x e) := e.weak.simple _
  have p := Ball.translate hp (grid_weak e n k) (size_of_term x e) a
  have q := Ball.translate hp (grid_weak e n (k+1)) (size_of_term x e) b
  rw [finish] at p q
  have m := ht A le_rfl (l.trans r).le
  have j := ht B (l.trans r).le le_rfl
  refine ⟨head x e+A,head x e+B,scale_path h (by rw [m.2]; exact e.integer_grid_path _ _ m.1)
    (e.grid_weak _ _) a,scale_path h (by rw [j.2]; exact e.integer_grid_path _ _ j.1)
    (e.grid_weak _ _) b,p,q,?_,?_,?_,by linarith only [eq,small],n,k,rfl,rfl⟩
  · rw [← finish]; exact add_lt_add_left l _
  · rw [← finish]; exact add_lt_add_left r _
  · rw [← ey]
    by_contra! bad
    have la := common_prefix p py bad.1
    have lb := common_prefix q py bad.2
    have sa : head x e + A < e.strict.trunc x := by rw [← finish]; exact add_lt_add_left l _
    have sb : e.strict.trunc x < head x e + B := by rw [← finish]; exact add_lt_add_left r _
    have f : head x e + A ≤ y := le_of_not_gt fun no => sa.asymm (prefix_gt la py no)
    have g : y ≤ head x e + B := le_of_not_gt fun no => sb.asymm (prefix_lt lb py no)
    exact (not_lt_of_ge ly) (abs_lt.mpr ⟨by linarith only [f,sb,eq],by linarith only [g,sa,eq]⟩)

theorem nondyadic_tail (h : e ∈ active x) (c : ¬dyadic (coeff x e))
    (hi : i < length (e.strict.trunc x)) :
    ∃ a b, Path (unitPoint x e) a ∧ Path (unitPoint x e) b ∧
      (word a).Prefix (word (e.strict.trunc x)) ∧
      (word b).Prefix (word (e.strict.trunc x)) ∧
      a < e.strict.trunc x ∧ e.strict.trunc x < b ∧
      i < length a ∧ i < length b := by
  obtain ⟨A,B,_,_,_,_,l,r,w,_,n,k,rfl,rfl⟩ := bracketing_paths h c hi 0
  rw [← finish,add_lt_add_iff_left] at l r
  have a := dominates_nonzero (e.strict.simple_sum (pure x e) (e.strict.simple_neg (e.simple_int n k)))
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr l.ne')
  have b := dominates_nonzero (e.strict.simple_sum (e.simple_int n (k+1)) (e.strict.simple_neg (pure x e)))
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr r.ne')
  rw [← sub_eq_add_neg] at a b
  obtain ⟨m,u⟩ := not_forall.mp (mt (confined (d := e)) (fun g => g a))
  obtain ⟨j,v⟩ := not_forall.mp (mt (confined (d := e)) (fun g => g b))
  rw [abs_of_pos (sub_pos.mpr l),not_lt] at u
  rw [abs_of_pos (sub_pos.mpr r),not_lt] at v
  have d : StrictAnti e.part := strictAnti_nat_of_succ_lt fun n => by
    linarith only [e.double_part n,e.part_pos (n+1)]
  obtain ⟨P,Q,f,g,s,t,p,q,_,z,M,K,rfl,rfl⟩ := bracketing_paths h c hi (max m j)
  refine ⟨_,_,f,g,s,t,p,q,?_⟩
  rw [← finish] at p q
  have left := (d.antitone (le_max_left m j)).trans u
  have right := (d.antitone (le_max_right m j)).trans v
  have aux (J : ℤ) (a : (K:Surreal.{u})*e.part M ≤ J*e.part M)
      (b : (J:Surreal.{u})*e.part M ≤ ((K+1:ℤ):Surreal.{u})*e.part M) :
      i < length (head x e + J*e.part M) := by
    obtain ⟨c₁,c₂⟩ := inside_grid k n (e.simple_int M J)
      (by linarith only [left,z,q,a]) (by linarith only [right,z,p,b])
    have hp : e.weak.Simple (head x e) := e.weak.simple _
    rcases w with w|w
    · exact w.trans_le (Ball.translate hp (e.grid_weak _ _) (e.grid_weak _ _) c₁).1
    · exact w.trans_le (Ball.translate hp (e.grid_weak _ _) (e.grid_weak _ _) c₂).1
  have jl := (lt_of_add_lt_add_left (p.trans q)).le
  exact ⟨aux _ le_rfl jl,aux _ jl le_rfl⟩

end Scale
end Dissertation.B045
