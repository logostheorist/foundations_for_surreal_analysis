import SurrealAnalysis.Runs.Gap

/-! The dyadic boundary of two adjacent terms. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {x t : Surreal.{u}} {e d : Scale.{u}} {i : Ordinal.{u}}

def coordinate (d : Scale.{u}) : Surreal.{u} →+ ℝ where
  toFun x := coeff x d
  map_zero' := by
    have a := congrFun (coeff_add (0 : Surreal.{u}) 0) d
    rw [zero_add,Pi.add_apply] at a
    linarith
  map_add' a b := congrFun (coeff_add a b) d

theorem simple_part (d : Scale.{u}) (n : ℕ) : d.strict.Simple (d.part n) := by
  suffices a : d.strict.trunc (d.part n) = d.part n by
    exact a ▸ d.strict.simple _
  induction n with
  | zero =>
    rw [part_zero]
    have h := d.self_term
    rw [term,d.weak.trunc_zero (Dom.refl _),sub_zero] at h
    exact h
  | succ n ih =>
    rw [← double_part d n,Ball.trunc_add] at ih
    linarith

theorem simple_int (d : Scale.{u}) (n : ℕ) (k : ℤ) :
    d.strict.Simple (k * d.part n) := by
  let T : Surreal.{u} →+ Surreal.{u} := ⟨⟨d.strict.trunc,d.strict.trunc_zero d.strict.zero⟩,
    d.strict.trunc_add⟩
  have h : T (k * d.part n) = k * d.part n := by
    rw [← zsmul_eq_mul,map_zsmul]
    exact congrArg (k • ·) (d.strict.same (simple_part d n))
  exact h ▸ d.strict.simple _

theorem ratio_part (d : Scale.{u}) (n : ℕ) : d.coordinate (d.part n) * 2^n = 1 := by
  induction n with
  | zero => rw [part_zero,pow_zero,mul_one]; exact d.coeff_one
  | succ n ih =>
    rw [← double_part d n,map_add] at ih
    rw [pow_succ]
    linarith

theorem grid_weak (d : Scale.{u}) (n : ℕ) (k : ℤ) :
    d.weak.mem (k*d.part n) := by
  have aux (m : ℕ) : d.weak.mem (m*d.part n) := by
    induction m with
    | zero => simpa using d.weak.zero
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact d.weak.add ih (d.small_part _)
  cases k with
  | ofNat m => simpa using aux m
  | negSucc m => simpa [Int.cast_negSucc,add_mul] using d.weak.neg (aux (m+1))

theorem identical {a b : Surreal.{u}} (ha : d.strict.Simple a) (hb : d.strict.Simple b)
    (l : d.weak.mem a) (r : d.weak.mem b) (h : d.coordinate a = d.coordinate b) :
    a = b := by
  have eq (x : Surreal.{u}) (hs : d.strict.Simple x) (hw : d.weak.mem x) :
      term x d = x := by rw [term,d.strict.same hs,d.weak.trunc_zero hw,sub_zero]
  apply coeff_injective
  funext f
  have k : coeff a d = coeff b d := h
  calc
    _ = coeff (term a d) f := by rw [eq a ha l]
    _ = coeff (term b d) f := by
      rw [term_coeff,term_coeff]
      split
      next v => rw [ext_val v] at k; exact k
      · rfl
    _ = _ := by rw [eq b hb r]

theorem grid_coord (d : Scale.{u}) (n : ℕ) (k : ℤ) :
    d.coordinate (k * d.part n) * 2^n = k := by
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_assoc,d.ratio_part,mul_one]

theorem grid (x : Surreal.{u}) (d : Scale.{u}) (n : ℕ) (k : ℤ) :
    term x d = k*d.part n ↔ coeff x d * 2^n = k := by
  have hz : d.coordinate (term x d) = coeff x d := by
    change coeff (term x d) d = _
    rw [term_coeff,if_pos rfl]
  constructor
  · intro h
    rw [← hz,h,grid_coord]
  · intro h
    apply identical (pure x d) (simple_int d n k) (size_of_term x d) (grid_weak d n k)
    exact mul_right_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
      (by rw [hz,h,grid_coord])

theorem previous_head (p : previous x e d) : head x e = d.strict.trunc x := by
  apply coeff_injective
  funext f
  rw [head,weak_coeff,strict_coeff]
  by_cases h : f ∈ active x
  · have u : e.val < f.val ↔ d.val ≤ f.val :=
      ⟨fun r => p.2 _ ⟨h,r⟩,fun r => p.1.2.trans_le r⟩
    simp only [u]
  · simp only [not_ne_iff.mp (mt f.nonzero_iff.mp h),ite_self]

theorem gap_grid (x : Surreal.{u}) (d : Scale.{u}) (n : ℕ) (k : ℤ)
    (h : (word d.val).Prefix (word t)) (p : 0 < t)
    (sm : d.strict.mem t) :
    Gap (d.part n - t) (head x d + k*d.part n) :=
  (gap_head x d (d.weak.sub (small_part d n) (d.incl _ sm))).add
    ((gap_part h p sm n).int k)

theorem previous_gap (p : previous x e d) (c : dyadic (coeff x d))
    (h : (word d.val).Prefix (word t)) (q : 0 < t) (sm : d.strict.mem t) :
    ∃ n, Gap (d.part n - t) (head x e) := by
  obtain ⟨n,k,a⟩ := c
  rw [previous_head p,← finish x d,(grid x d n k).mpr a]
  exact ⟨n,gap_grid x d n k h q sm⟩

theorem boundary_positive (h : e ∈ active x)
    (p : previous x e d) (c : dyadic (coeff x d))
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (l : 0 < term x e) :
    ∃ n, (word (head x e)).Prefix (word (head x e + d.part n)) ∧
      (word (head x e + d.part n)).Prefix (word (e.strict.trunc x)) := by
  have g := (sign_magnitude h (size_of_term x e) (term_dom h) b hi).1
  rw [abs_of_pos l] at g
  have sm := nest p.1.2 _ (size_of_term x e)
  obtain ⟨n,a⟩ := previous_gap p c g l sm
  have m := part_interval g l sm (n+1)
  rw [← finish]
  refine ⟨n+1,a.to_prefix ?_,Gap.translate a
    ⟨m.1,le_rfl,fun _ u v => m.2.2 _ u (v.trans m.2.1)⟩
    (by linarith only [d.double_part n,d.part_pos (n+1)])⟩
  rw [add_sub_cancel_left,abs_of_pos (d.part_pos _)]
  linarith only [m.1,d.double_part n, (part_interval g l sm (n+2)).1,d.double_part (n+1),d.part_pos (n+2)]

theorem boundary_negative (h : e ∈ active x)
    (p : previous x e d) (c : dyadic (coeff x d))
    (b : d.exponent.branch e.exponent i) (hi : i < e.exponent.len)
    (l : term x e < 0) :
    ∃ n, (word (head x e)).Prefix (word (head x e - d.part n)) ∧
      (word (head x e - d.part n)).Prefix (word (e.strict.trunc x)) := by
  have g := (sign_magnitude h (size_of_term x e) (term_dom h) b hi).1
  rw [abs_of_neg l] at g
  have sm := d.strict.neg (nest p.1.2 _ (size_of_term x e))
  obtain ⟨n,a⟩ := previous_gap p c g (neg_pos.mpr l) sm
  have m := part_interval g (neg_pos.mpr l) sm (n+1)
  have u := Gap.translate a.neg (show Minimal _ (d.part (n+1)) _ from
    ⟨m.1,le_rfl,fun _ v w => m.2.2 _ v (w.trans m.2.1)⟩)
    (by linarith only [d.double_part n,d.part_pos (n+1)])
  rw [← finish]
  refine ⟨n+1,a.to_prefix ?_,by simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using reverse_prefix u⟩
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (d.part_pos _)]
  linarith only [d.double_part n, (part_interval g (neg_pos.mpr l) sm (n+2)).1,
    d.double_part (n+1),d.part_pos (n+2)]

end Dissertation.B045.Scale
