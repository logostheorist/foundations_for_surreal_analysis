import SurrealAnalysis.BirthdayFields.P2CuestaGeometric

/-! Leading exponents and the translated support up to a chosen scale. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

open Dissertation.B045 Dissertation.B047
open Dissertation.B045.Scale (coeff active)
open Ordinal _root_.Order
open scoped Classical NaturalOps
open Dissertation.Phase2.Summation
variable {D : Ordinal.{u}} {d e f : Scale.{u}}

theorem index_active (hx : x ≠ 0) (i : ind x = power d) : d ∈ active x := by
  have h := (ind_eq_iff hx).1 i
  rw [scale_value] at h
  apply Scale.active_iff.2
  rw [d.weak.trunc_zero h.1]
  intro eq
  have k := d.strict.symm (d.strict.close x)
  rw [eq,_root_.sub_zero] at k
  exact k h.2

theorem active_index (a : d ∈ active x) : x ≠ 0 ∧ power d ≤ ind x := by
  have b : Dom d.val x := by
    by_contra n
    exact d.nonzero_iff.2 a (coeff_tiny n)
  have n : x ≠ 0 := by
    intro e
    rw [e] at b
    exact d.strict.zero b
  exact ⟨n,(le_ind_iff n).2 ((scale_value d).symm ▸ b)⟩

theorem index_mem (h : omega0 ^ D = D) (m : x ∈ Facts.epsilonField h) :
    ind x ∈ Facts.epsilonField h := by
  by_cases n : x = 0
  · simp only [n,ind,ne_eq,not_true_eq_false,dif_neg,not_false_eq_true]
    exact (Facts.epsilonField h).zero_mem
  obtain ⟨d,a⟩ := onto (ind x)
  apply (Facts.mem_epsilonField h _).2
  rewrite [← a]
  exact ((omega_lower _).trans (Facts.scale_shorter (index_active n a.symm))).trans_lt m

theorem omega_mem (h : omega0 ^ D = D) (m : x ∈ Facts.epsilonField h) :
    omegaMap x ∈ Facts.epsilonField h := by
  apply (Facts.mem_epsilonField h _).2
  exact (Dissertation.SurdReview.omega_upper x).trans_lt
    (((opow_lt_opow_iff_right one_lt_omega0).2 ((Facts.mem_epsilonField h _).1 m)).trans_eq h)

theorem scalar_mem (h : omega0 ^ D = D) (r : ℝ) :
    real r ∈ Facts.epsilonField h := by
  apply (Facts.mem_epsilonField h _).2
  apply (Facts.real_length r).trans_lt
  have t : 1 < D := (Facts.tower_one _).trans_eq (Facts.epsilon_tower h)
  exact (opow_one _).symm.trans_lt (((opow_lt_opow_iff_right one_lt_omega0).2 t).trans_eq h)

theorem before_order (a : d ∈ active x) : Prior (d.weak.trunc x) x :=
  prior_iff.2 ⟨d.weak.trunc_prefix _, (Scale.grows a).trans_le (d.strict.shorter _)⟩

theorem before_error (a : d ∈ active x) :
    d.weak.trunc x - x ≠ 0 ∧ ind (d.weak.trunc x - x) = power d := by
  have n := sub_ne_zero.mpr (before_order a).2
  refine ⟨n,(ind_eq_iff n).2 ?_⟩
  rw [scale_value]
  refine ⟨d.weak.close _,?_⟩
  by_contra l
  have t := d.strict.trunc_eq (show d.strict.mem (d.weak.trunc x-x) from l)
  have k := d.strict.unique (a := d.weak.trunc x)
    (fun y g => d.weak.simple x y (d.incl _ g))
    (show d.strict.mem (d.weak.trunc x - d.weak.trunc x) by rw [_root_.sub_self]; exact d.strict.zero)
  exact Scale.active_iff.1 a (t.symm.trans k)

theorem scale_only (a : d ∈ active e.val) : d = e := by
  have c := Scale.term_coeff e.val e d
  rw [Scale.self_term] at c
  by_contra l
  exact d.nonzero_iff.2 a (c.trans (if_neg (fun t => l (Scale.ext_val t.symm))))

def inverseScale (d : Scale.{u}) := (onto (-power d)).choose

theorem inverse_val (d : Scale.{u}) : (inverseScale d).val = d.val⁻¹ := by
  rw [← scale_value,show power (inverseScale d) = -power d from (onto _).choose_spec,
    omega_neg,scale_value]

def normalizedScale (d e : Scale.{u}) := scaleProduct d (inverseScale e)

theorem normalized_value (d e : Scale.{u}) : (normalizedScale d e).val = d.val/e.val := by
  change d.val*(inverseScale e).val = _
  rw [inverse_val,div_eq_mul_inv]

theorem normalized_power (d e : Scale.{u}) :
    power (normalizedScale d e) = power d - power e := by
  rw [normalizedScale,power_add,show power (inverseScale e) = -power e from (onto _).choose_spec]
  rfl

theorem normalized_active (a : f ∈ active (x/e.val)) :
    ∃ d ∈ active x, normalizedScale d e = f := by
  rw [div_eq_mul_inv,← inverse_val] at a
  obtain ⟨d,b,t,c,k⟩ := product_support a
  rw [scale_only c] at k
  exact ⟨d,b,Scale.ext_val k⟩

end Dissertation.Phase2.Cuesta.Ehrlich
