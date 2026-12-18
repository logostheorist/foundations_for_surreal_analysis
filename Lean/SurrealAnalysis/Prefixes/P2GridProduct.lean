import SurrealAnalysis.Prefixes.P2DyadicLength

/-! Addendum 13. The birthday estimate for products of dyadic multiples. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}

theorem weight_bound (d : Scale.{u}) : W d ≤ length d.val :=
  (low_mass d).symm.trans_le (mass_bd _ _)

theorem cast_product (m n : ℕ) : ((m*n:ℕ):Ordinal.{u}) = m ⨳ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Nat.cast_add,ih,Nat.cast_succ,nmul_add_one,nadd_nat]

theorem cost_product (h : ScaleEstimate d e) (m n : ℕ) :
    cost (scaleProduct d e) (n + m + m*n) ≤ cost d m ⨳ cost e n := by
  let Q := W d ⨳ W e
  apply le_trans (b := length d.val ⨳ length e.val ♯ Q ⨳ (↑(n+m+m*n:ℕ)))
    (nadd_le_nadd h (nmul_le_nmul_right (wProduct d e) _))
  have a := nmul_le_nmul_right (nmul_le_nmul_right (weight_bound d) (W e)) (n:Ordinal.{u})
  have b := nmul_le_nmul_right (nmul_le_nmul_left (weight_bound e) (W d)) (m:Ordinal.{u})
  rw [nmul_assoc (length d.val) (W e)] at a
  rw [nmul_assoc (W d) (length e.val),nmul_comm (length e.val),← nmul_assoc (W d) _ (length e.val)] at b
  unfold cost Q
  rw [Nat.cast_add,Nat.cast_add,← nadd_nat,← nadd_nat,cast_product,
    nmul_nadd,nmul_nadd,nadd_nmul,nmul_nadd,nmul_nadd,← nadd_assoc,← nadd_assoc,← nadd_assoc]
  refine nadd_le_nadd (nadd_le_nadd (nadd_le_nadd le_rfl a) b) ?_
  rw [nmul_assoc,nmul_assoc,← nmul_assoc (W e),nmul_comm (W e) (m:Ordinal.{u}),nmul_assoc]

theorem normalize (d : Scale.{u}) (k n : ℕ) (p : 0 < k) :
    ∃ j l a : ℕ, k*d.part n = j*d.part l ∧ j ≤ (a+1)*2^l ∧
      cost d (a+l) ≤ length (k*d.part n) := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact ⟨j+1,0,j,rfl,by simp,by rw [part_zero,Nat.add_zero,integer_length]⟩
  | succ n ih =>
    rcases show ∃ j, k = 2*j ∨ k = 2*j+1 from ⟨k/2,by omega⟩ with ⟨j,rfl|rfl⟩
    · rw [twice]
      exact ih j (by omega)
    let a := 2*j / 2^(n+1)
    have t := Nat.lt_mul_div_succ (2*j) (show 0 < 2^(n+1) by positivity)
    rw [Nat.mul_comm (2^(n+1))] at t
    exact ⟨_,_,a,rfl,t,lower_grid _ _ _ _ (Nat.lt_succ_of_le (Nat.div_mul_le_self _ _)) (.inr (by omega))⟩

theorem part_product (d e : Scale.{u}) (m n : ℕ) :
    d.part m * e.part n = (scaleProduct d e).part (m+n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,part_zero,Scale.part,Scale.part,mul_assoc]
    rfl
  | succ n ih =>
    apply mul_left_cancel₀ (show (2:Surreal.{u}) ≠ 0 by norm_num)
    rw [two_mul,two_mul,← mul_add,double_part,Nat.add_succ,double_part,ih]

def Bound (x y : Surreal.{u}) : Prop := length (x*y) ≤ length x ⨳ length y

theorem grid_product (h : ScaleEstimate d e) (i j m n : ℕ) (p : 0 < i) (q : 0 < j) :
    Bound (i*d.part m) (j*e.part n) := by
  obtain ⟨k,r,a,xk,bk,hk⟩ := normalize d i m p
  obtain ⟨l,s,b,yl,bl,hl⟩ := normalize e j n q
  apply le_trans _ ((cost_product h (a+r) (b+s)).trans
    ((nmul_le_nmul_right hk _).trans (nmul_le_nmul_left hl _)))
  rw [xk,yl,mul_mul_mul_comm,← Nat.cast_mul,part_product]
  have t := Nat.mul_le_mul bk bl
  rw [Nat.mul_mul_mul_comm,← pow_add,show (a+1)*(b+1) = (a*b+a+b)+1 by ring] at t
  apply (upper_grid _ _ _ _ t).trans
  exact cost_mono _ (by nlinarith)

end Dissertation.Phase2.PureLengths
