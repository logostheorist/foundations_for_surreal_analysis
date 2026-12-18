import SurrealAnalysis.Prefixes.P2CoefficientLift
import SurrealAnalysis.Runs.P2SignPlusAdd
import SurrealAnalysis.Runs.P2SignConcat

/-! Fact 4(16). Relate the lower prefix weight of a scale to the
number of positive signs of its exponent. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open Signs Cuesta

theorem weight_power (D : Scale.{u}) : W D = omega0 ^ plusCount (power D) := by
  generalize eq : plusCount (power D) = i
  induction i using Ordinal.induction generalizing D with
  | h i ih =>
  subst i
  apply le_antisymm
  case a =>
    rw [← low_mass]
    apply cofinalBound (principal_natural _)
    rintro _ _ ⟨t,u,rfl⟩
    rcases u.nn.eq_or_lt with h|h
    · rw [← h,length_zero]
      exact ⟨fun _ => False,fun i hi => (hi.not_le (Ordinal.zero_le i)).elim,
        (nullmass _ _ (fun _ _ => id)).trans_lt (opow_pos _ omega0_pos)⟩
    obtain ⟨d,a,b⟩ := exists_scale h.ne'
    have dp := d.simplest h a b
    have l : d.val < D.val := lt_of_not_ge fun w =>
      u.tiny ((posDom D.pos.le w).trans b)
    have pr := chain_prefix dp u.1
    obtain ⟨n,hn⟩ := a
    rw [abs_of_pos h,abs_of_pos d.pos] at hn
    have lt : t < ((n+1:ℕ):Surreal.{u})*d.val := by rw [Nat.cast_succ,add_mul,one_mul]; linarith [d.pos]
    have ll := (lowerDay u.1 (nat_prefix pr D.pos (smaller l) (n+1)) u.2
      (tinyLower (shorter pr l.ne) l (n+1))).mpr lt
    exact ⟨_,fun _ k s => ⟨s,k.trans ll⟩,(lowBound pr l n).trans_lt ((ih _ (left_plus_lt (x := power d) ⟨⟨lift_prefix pr,(power_lt.mpr l).ne⟩,power_lt.mpr l⟩) d rfl).trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (left_plus_lt ⟨⟨lift_prefix pr,(power_lt.mpr l).ne⟩,power_lt.mpr l⟩)))⟩
  have hw : W D = omega0 ^ log omega0 (mass (length D.val) (low D)) := by
    unfold W weight leading
    rw [if_neg (fun t => (wpos D).ne' ((leading_zero _).mpr t))]
  rw [hw]
  apply opow_le_opow_right omega0_pos
  by_contra! l
  obtain ⟨z,hz,m⟩ := left_realization l
  obtain ⟨g,rfl⟩ := onto z
  have p := omega_prefix hz.1.1
  rw [scale_value,scale_value] at p
  have lt := wStrict p (power_lt.mp hz.2)
  rw [ih _ (m.trans_lt l) g rfl,m,hw] at lt
  exact lt_irrefl _ lt

theorem real_product (r s : ℝ) :
    length (real.{u} r * real s) ≤ length (real.{u} r) ⨳ length (real.{u} s) := by
  have h := item18 (0:Surreal.{u}) 0 r s
  unfold Signs.Facts.Inequality at h
  rwa [CutReview.om_zero,one_mul,one_mul] at h

end Dissertation.Phase2.PureLengths
