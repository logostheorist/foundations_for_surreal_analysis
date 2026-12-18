import SurrealAnalysis.Prefixes.P2LastCoefficient

/-! Fact 4(14). The finite birthday of a positive dyadic splits
at the greatest integer below it, with equality allowed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open Signs Cuesta _root_.Order

theorem reduce_den {r : ℝ} (p : 0 < r) (h : dyadic r) :
    ∃ n k : ℕ, r*2^n = k ∧ (n = 0 ∨ k%2 = 1) := by
  obtain ⟨n,k,_,t⟩ := as_grid p h
  clear p h
  induction n generalizing k with
  | zero => exact ⟨_,_,t,.inl rfl⟩
  | succ n ih =>
    by_cases g : k%2 = 1
    · exact ⟨_,_,t,.inr g⟩
    apply ih (k/2) (by omega)
    have u : k = 2*(k/2) := by omega
    rw [pow_succ,← mul_assoc] at t
    have v := congrArg (Nat.cast : ℕ → ℝ) u
    rw [Nat.cast_mul,Nat.cast_ofNat] at v
    linarith

theorem real_reduced {r : ℝ} {n k a : ℕ} (t : r*2^n = k) (lo : a*2^n < k)
    (hi : k ≤ (a+1)*2^n) (red : n = 0 ∨ k%2 = 1) :
    length (real.{u} r) = 1 + ((a+n:ℕ):Ordinal.{u}) := by
  have e := grid_eq unitScale.{u} t
  rw [unit_val,one_mul] at e
  rw [e,reduced_cost _ lo hi red,unit_cost]

theorem dyadic_floor {r : ℝ} (p : 0 < r) (h : dyadic r) :
    length (real.{u} r) =
    length (⌊r⌋₊:Surreal.{u}) ♯ length (real.{u} (r-⌊r⌋₊)) := by
  let a := ⌊r⌋₊
  have l : (a:ℝ) ≤ r := Nat.floor_le p.le
  rcases l.eq_or_lt with q|q
  · change length (real r) = length (a:Surreal.{u}) ♯ length (real (r-a))
    rw [← q,_root_.sub_self,map_zero,length_zero,nadd_zero,map_natCast]
  obtain ⟨n,k,t,red⟩ := reduce_den p h
  have lo : a*2^n < k := by
    have g := (mul_lt_mul_of_pos_right q (show (0:ℝ) < 2^n by positivity)).trans_eq t
    exact_mod_cast g
  have hi : k ≤ (a+1)*2^n := by
    have g := t.symm.trans_lt (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one r)
      (show (0:ℝ) < 2^n by positivity))
    exact_mod_cast g.le
  let j := k-a*2^n
  have v : (r-a)*2^n = (j:ℝ) := by
    rw [sub_mul,t,show j = k-a*2^n from rfl,Nat.cast_sub lo.le,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have u : n = 0 ∨ j%2 = 1 := by
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      unfold j
      rw [pow_succ,← Nat.mul_assoc] at lo ⊢
      omega
  have b := real_reduced.{u} (a := 0) v (by rw [zero_mul]; exact Nat.sub_pos_of_lt lo)
    (by rw [zero_add,one_mul]; rw [Nat.add_mul,one_mul] at hi; unfold j; omega) u
  have len : length (a:Surreal.{u}) = a := by rw [← Signs.Facts.nat_emb,B060.length_ordinal]
  change length (real r) = length (a:Surreal.{u}) ♯ length (real (r-a))
  rw [real_reduced t lo hi red,b,len,Nat.zero_add,Nat.cast_add,← add_assoc,← nadd_nat,← nadd_nat,← nadd_nat,
    ← nadd_assoc,nadd_comm 1]

end Dissertation.Phase2.PureLengths
