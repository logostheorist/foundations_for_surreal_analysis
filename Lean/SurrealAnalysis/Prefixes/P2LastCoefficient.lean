import SurrealAnalysis.Prefixes.P2ScalarFormula

/-! In Fact 4(16d) subtraction by a natural number is in the surreal field.
The Cantor coefficient at exponent b is the finite remainder after
ordinary division by ω^b, followed by reduction modulo ω. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open Signs Cuesta _root_.Order B049
local notation "ι" => Ordinal.toSurreal

def digit (a b : Ordinal.{u}) := (a / omega0 ^ b) % omega0

theorem digit_finite (a b : Ordinal.{u}) : digit a b < omega0 :=
  Ordinal.mod_lt _ omega0_ne_zero

theorem digit_unique (a b : Ordinal.{u}) (q r : Ordinal.{u}) (m : ℕ)
    (hr : r < omega0 ^ b)
    (ha : a = omega0 ^ succ b * q + omega0 ^ b * m + r) :
    digit a b = m := by
  rw [opow_succ,mul_assoc,← mul_add] at ha
  rw [digit,ha,Ordinal.mul_add_div _ (opow_pos b omega0_pos).ne',
    Ordinal.div_eq_zero_of_lt hr,add_zero,Ordinal.mul_add_mod_self,
    Ordinal.mod_eq_of_lt (nat_lt_omega0 _)]

theorem principal_increment {a k : Ordinal.{u}} (p : k ≠ 0)
    (g : Principal (· ♯ ·) k) (h : k ∣ a) : a ♯ k = a+k := by
  refine le_antisymm ((block_bound p g _ _).trans ?_) (add_le_nadd _ _)
  rw [B045.block,Ordinal.div_self p,nadd_one,Ordinal.mod_eq_zero_of_dvd h,
    Ordinal.mod_eq_zero_of_dvd (dvd_refl _),nadd_zero,add_zero,Ordinal.mul_succ,Ordinal.div_mul_cancel p h]

theorem limit_digit (d : Scale.{u}) :
    ι (length d.val + W d * omega0) = ι (length d.val) +
      ι (W d) * (ι omega0 - ι (digit (length d.val) (plusCount (power d)))) := by
  let b := plusCount (power d)
  let t := length d.val / W d
  let m := t % omega0
  let H := W d * omega0 * (t / omega0)
  have digit_eq : digit (length d.val) b = m := by rw [digit,← show W d = omega0 ^ b from weight_power d]
  have split : length d.val = H + W d*m := by
    unfold H m
    rw [mul_assoc,← mul_add,Ordinal.div_add_mod]
    exact (Ordinal.div_mul_cancel (wpos _).ne' (scale_divisible d)).symm
  have k : W d * omega0 = omega0 ^ succ b := by rw [weight_power,opow_succ]
  have wk : W d ⨳ omega0 = W d * omega0 := by
    rw [k,weight_power]
    simpa only [opow_one,nadd_one] using Measures.natural_powers b 1
  have hm : H ♯ (W d ⨳ m) = H + W d*m := by
    obtain ⟨n,hn⟩ := lt_omega0.mp (show m < omega0 from Ordinal.mod_lt _ omega0_ne_zero)
    rw [hn]
    have hd : W d ∣ H := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,nmul_add_one,← nadd_assoc,ih,
        natural_increment (B045.dvd_add hd (dvd_mul_right _ _)),mul_add,mul_one,add_assoc]
  have hk : H ♯ (W d * omega0) = H + W d * omega0 :=
    principal_increment (mul_pos (wpos d) omega0_pos).ne'
      (by rw [k]; exact principal_natural _) (dvd_mul_right _ _)
  have absorb : W d * m + W d * omega0 = W d * omega0 := by
    rw [← mul_add,Ordinal.add_omega0 (show m < omega0 from Ordinal.mod_lt _ omega0_ne_zero)]
  rw [digit_eq,split,add_assoc,absorb,← hm,← hk,emb_add,emb_add,emb_mul,← wk,emb_mul]
  ring

theorem scalar_nondyadic (x : Surreal.{u}) {r : ℝ} (p : 0 < r) (h : ¬dyadic r) :
    ι (length (omegaMap x * real r)) = ι (length (omegaMap x)) +
    ι (omega0 ^ plusCount x) * (ι omega0 - ι (digit (length (omegaMap x)) (plusCount x))) := by
  obtain ⟨d,rfl⟩ := onto x
  rw [scale_value,nondyadic_exact d p h,← weight_power]
  exact limit_digit d

end Dissertation.Phase2.PureLengths
