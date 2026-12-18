import SurrealAnalysis.Runs.P2SignRunLaw

/-! Least positive lengths of constant runs fixed simultaneously below a.
The input p counts preceding plus signs, even if the next sign is minus. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Stretch
open Ordinal _root_.Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero phi phi_normal phi_fixed)
open Dissertation.SurdReview (Prior prior_shorter)
open Omega
variable {x y z : Surreal.{u}} {i j t a : Ordinal.{u}} {s : Bool}

variable {b p q : Ordinal.{u}}

theorem large (h : 0 < a) (p : Ordinal.{u}) :
    omega0 ≤ phi a p := by
  have e := phi_fixed h p
  rw [Dissertation.B060.phi_zero] at e
  exact (show omega0 ≤ omega0 ^ phi a p by
    simpa using opow_le_opow_right omega0_pos (one_le_iff_pos.mpr (pos a p))).trans_eq e

theorem minus_bounds (h : 0 < a) (l : b < a) (p : Ordinal.{u}) :
    let q := phi a p
    q ^ (omega0 ^ b) ≤ minus b q ∧ minus b q ≤ q ^ (omega0 ^ b + 1) := by
  dsimp
  rcases eq_or_ne b 0 with rfl|g
  · have e := phi_fixed h p
    rw [Dissertation.B060.phi_zero] at e
    simp only [minus,if_true,opow_zero,opow_add,opow_one,e]
    rw [opow_succ,opow_one]
    exact ⟨Ordinal.le_mul_left _ omega0_pos,(isNormal_mul_right (pos _ _)).monotone (large h _)⟩
  rw [minus,if_neg g,phi_fixed l]
  exact ⟨le_rfl,opow_le_opow_right (pos _ _) (le_succ _)⟩

theorem threshold (h : 0 < a) (l : b < a) (p : Ordinal.{u}) :
    minus b (phi a p) * minus a p = minus a p := by
  let q := phi a p
  have e : minus a p = q ^ (omega0 ^ a) := if_neg h.ne'
  have hm : omega0 ^ b + 1 < omega0 ^ a := by
    have g := (isNormal_opow one_lt_omega0).strictMono l
    exact (isLimit_opow_left isLimit_omega0 h.ne').succ_lt g
  refine le_antisymm ?_ (Ordinal.le_mul_right _ (minus_pos _ _))
  rw [e]
  refine (mul_le_mul_right' (minus_bounds h l p).2 (q ^ omega0 ^ a)).trans ?_
  rw [← opow_add,add_omega0_opow hm]

theorem pow_bound (ht : 0 < t) (hq : 1 < q) (l : q*t ≤ t) : q ^ omega0 ≤ t := by
  rw [(isNormal_opow hq).apply_of_isLimit isLimit_omega0]
  apply Ordinal.iSup_le
  intro i
  obtain ⟨n,e⟩ := lt_omega0.mp i.property
  rw [e]
  clear e
  induction n with
  | zero => simpa using one_le_iff_pos.mpr ht
  | succ n ih =>
    rw [Nat.cast_succ,← show (1 : Ordinal.{u}) + n = n + 1 by exact
      mod_cast (Nat.add_comm 1 n),opow_add,opow_one]
    exact ((isNormal_mul_right (zero_lt_one.trans hq)).monotone ih).trans l

theorem least_minus (h : 0 < a) (ht : 0 < t)
    (fix : ∀ b < a, minus b (phi a p) * t = t) : minus a p ≤ t := by
  let q := phi a p
  have g : 1 < q := one_lt_omega0.trans_le (large h p)
  have step (b) (l : b < a) : q ^ (omega0 ^ succ b) ≤ t := by
    rw [opow_succ,opow_mul]
    have z : 1 < q ^ omega0 ^ b := by
      have r := opow_le_opow_right (zero_lt_one.trans g) (one_le_iff_pos.mpr (opow_pos b omega0_pos))
      rw [opow_one] at r
      exact g.trans_le r
    apply pow_bound ht z
    exact (mul_le_mul_right' (minus_bounds h l p).1 t).trans_eq (fix b l)
  rw [minus,if_neg h.ne']
  rcases Ordinal.zero_or_succ_or_limit a with z|⟨b,e⟩|l
  · exact (h.ne' z).elim
  · change q ^ omega0 ^ a ≤ t; rw [e]; exact step b (by rw [e]; exact lt_succ _)
  have n := (isNormal_opow g).trans (isNormal_opow one_lt_omega0)
  change q ^ omega0 ^ a ≤ t
  rw [show q ^ omega0 ^ a = ⨆ i : Set.Iio a, q ^ omega0 ^ i.val from n.apply_of_isLimit l]
  exact Ordinal.iSup_le fun i => (n.monotone (le_succ _)).trans (step i i.property)


theorem width_pos (a p : Ordinal.{u}) (s : Bool) : 0 < width a p s := by
  cases s
  · exact minus_pos _ _
  exact pos _ _

theorem block_fix (h : 0 < a) (l : b < a) (p : Ordinal.{u}) (s : Bool) :
    block b (phi a p) s (width a p s) = width a p s := by
  cases s
  · exact threshold h l p
  simp only [width,block,if_true,if_neg (pos a (p+1)).ne',
    phi_fixed l]
  rw [absorb ((phi_normal a).strictMono (show p < p+1 from lt_succ _)),phi_fixed l]

theorem block_least (h : 0 < a) (ht : 0 < t)
    (fix : ∀ b < a, block b (phi a p) s t = t) : width a p s ≤ t := by
  cases s
  · exact least_minus h ht fix
  simp only [block,if_true,if_neg ht.ne'] at fix
  have e : phi a p + t = t :=
    le_antisymm ((phi_normal 0).le_apply.trans_eq (fix 0 h)) (Ordinal.le_add_left _ _)
  have hi : phi a p < t := (lt_add_of_pos_right _ ht).trans_eq e
  have mem : t ∈ Set.range (phi a) := by
    rw [Dissertation.B060.phi_eq_enumeration h.ne',
      range_enumOrd (not_bddAbove_fp_bfamily.{u,u} (fun b _ => phi_normal b))]
    simp only [Set.mem_iInter,Function.mem_fixedPoints_iff]
    exact fun b l => by simpa only [e] using fix b l
  obtain ⟨z,rfl⟩ := mem
  exact (phi_normal a).monotone (succ_le_iff.mpr ((phi_normal a).strictMono.lt_iff_lt.mp hi))

end Dissertation.Phase2.Signs.Stretch
