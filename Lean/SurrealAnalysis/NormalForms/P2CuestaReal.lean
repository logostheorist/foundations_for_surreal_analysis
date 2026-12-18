import SurrealAnalysis.NormalForms.P2CuestaScales
import SurrealAnalysis.NormalForms.P2Pure
import SurrealAnalysis.Pairs.CoefficientProduct

/-! §2.3. Real coefficients in the actual ordered field. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff term active)
variable {e d : Scale.{u}} {x y : Surreal.{u}} {r s : ℝ}

theorem pure_active (h : d ∈ active (NormalForm.pure e r)) : e = d := by
  by_contra ne
  exact (d.nonzero_iff.mpr h) ((pure_coeff e r d).trans (if_neg (mt Scale.ext_val ne)))

theorem pure_dom (e : Scale.{u}) (r : ℝ) : Dom (NormalForm.pure e r) e.val := by
  have h : Above e (NormalForm.pure e r) 0 := by
    intro d l
    rw [pure_coeff,if_neg l.ne,coeff_zero]
  simpa only [sub_zero] using above_mem.mp h

theorem pure_term (e : Scale.{u}) (r : ℝ) : term (NormalForm.pure e r) e = NormalForm.pure e r := by
  apply Scale.coeff_injective
  funext d
  rw [Scale.term_coeff,pure_coeff]
  split <;> rfl

theorem pure_add (e : Scale.{u}) (r s : ℝ) :
    NormalForm.pure e (r+s) = NormalForm.pure e r + NormalForm.pure e s := by
  apply Scale.coeff_injective
  funext d
  rw [Scale.coeff_add,Pi.add_apply,pure_coeff,pure_coeff,pure_coeff]
  split <;> simp

theorem pure_strict (e : Scale.{u}) : StrictMono (NormalForm.pure e) := by
  intro r s h
  apply compare_coeff (e := e)
  · intro d l
    rw [pure_coeff,pure_coeff,if_neg l.ne,if_neg l.ne]
  · rwa [pure_coeff,pure_coeff,if_pos rfl,if_pos rfl]

theorem pure_mul (e d : Scale.{u}) (r s : ℝ) :
    NormalForm.pure e r * NormalForm.pure d s = NormalForm.pure (scaleProduct e d) (r*s) := by
  apply Scale.coeff_injective
  funext t
  rw [pure_coeff]
  split
  next h =>
    rw [← Scale.ext_val h]
    have l : e.coordinate (NormalForm.pure e r) = r := (pure_coeff e r e).trans (if_pos rfl)
    have u : d.coordinate (NormalForm.pure d s) = s := (pure_coeff d s d).trans (if_pos rfl)
    exact (coord_product (pure_dom e r) (pure_dom d s)).trans (by rw [l,u])
  next h =>
    by_contra ne
    obtain ⟨a,ha,b,hb,v⟩ := product_support (t.nonzero_iff.mp ne)
    rw [← pure_active ha,← pure_active hb] at v
    exact h v

def unitScale : Scale.{u} := (onto 0).choose

theorem unit_val : unitScale.{u}.val = 1 := om_zero

theorem scale_unit_mul (e : Scale.{u}) : scaleProduct unitScale e = e :=
  Scale.ext_val (show unitScale.val * e.val = e.val by rw [unit_val,one_mul])

def real : ℝ →+* Surreal.{u} where
  toFun := NormalForm.pure unitScale
  map_zero' := pure_zero unitScale
  map_one' := (pure_one unitScale).trans unit_val
  map_add' := pure_add unitScale
  map_mul' r s := by rw [pure_mul,scale_unit_mul]

theorem real_strict : StrictMono real.{u} := pure_strict unitScale

theorem real_coeff (r : ℝ) (d : Scale.{u}) :
    coeff (real r) d = if 1 = d.val then r else 0 := by
  rw [← unit_val]
  exact pure_coeff _ _ _

theorem real_half : real (1/2) = (1/2 : Surreal.{u}) := by
  rw [map_div₀,map_one,map_ofNat]

theorem pure_eq (e : Scale.{u}) (r : ℝ) : NormalForm.pure e r = e.val * real r := by
  change _ = e.val * NormalForm.pure unitScale r
  rw [mul_comm,← pure_one e,pure_mul,scale_unit_mul,mul_one]

theorem term_eq (x : Surreal.{u}) (e : Scale.{u}) : term x e = e.val * real (coeff x e) := by
  rw [← pure_eq]
  apply Scale.coeff_injective
  funext d
  rw [Scale.term_coeff,pure_coeff]
  split
  next h => rw [Scale.ext_val h]
  · rfl

theorem dyadic_eq_grid (e : Scale.{u}) {n : ℕ} {k : ℤ} (h : r * 2^n = (k : ℝ)) :
    e.val * real r = k * e.part n := by
  rw [← pure_eq,← pure_term]
  exact (Scale.grid _ _ _ _).mpr (by rw [pure_coeff,if_pos rfl,h])

theorem real_dom (r : ℝ) : Dom (real.{u} r) 1 := unit_val ▸ pure_dom unitScale r

theorem coeff_of_scale (e d : Scale.{u}) :
    coeff e.val d = if e.val = d.val then 1 else 0 := (pure_one e) ▸ pure_coeff e 1 d

theorem leading_scale (h : x ≠ 0) :
    IsGreatest (support x) (omegaMap (ind x)) := by
  obtain ⟨e,he⟩ := onto (ind x)
  have v : omegaMap (ind x) = e.val := by rw [← he,scale_value]
  have l := ind_spec h
  rw [v] at l ⊢
  have a := e.weak.trunc_zero l.1
  constructor
  · rw [mem_support,Scale.nonzero_iff,Scale.active_iff,a]
    intro t
    have b := e.strict.symm (e.strict.close x)
    rw [t,sub_zero] at b
    exact b l.2
  · rintro _ ⟨⟨d,hd⟩,rfl⟩
    change d.val ≤ e.val
    by_contra! t
    have u := Scale.weak_coeff x e d
    rw [a,if_pos t,coeff_zero] at u
    exact (d.nonzero_iff.mpr hd) u.symm

end Dissertation.Phase2.Cuesta
