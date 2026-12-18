import SurrealAnalysis.NormalForms.P2CuestaDecomposition
import SurrealAnalysis.NormalForms.P2CuestaGrid
import SurrealAnalysis.Exponential.P2ExpOnto

/-! §6.3. Normalize the remainder by the actual leading term. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Cuesta NormalForm Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open scoped Dissertation.Phase2.Cuesta

theorem factor_positive {x : Surreal.{u}} (p : 0 < x) :
    ∃ (e : Scale.{u}) (z : Surreal.{u}), e.val = omegaMap (ind x) ∧
      0 < Scale.coeff x e ∧ Infinitesimal z ∧ 0 < 1 + z ∧
      x = e.val * real (Scale.coeff x e) * (1 + z) := by
  obtain ⟨e,he⟩ := Dissertation.B047.onto (ind x)
  have v : omegaMap (ind x) = e.val := by rw [← he,scale_value]
  have a := ind_spec p.ne'
  have m := (leading_scale p.ne').1
  rw [v] at a m
  have c := (mem_support e).mp m
  have w := e.weak.trunc_zero a.1
  have pos : 0 < Scale.coeff x e := by
    have l : Above e 0 x := above_iff.mpr (by rw [w]; exact e.weak.trunc_zero (Dom.zero _))
    have b := monotone_coeff l p.le
    rw [coeff_zero] at b
    exact lt_of_le_of_ne b c.symm
  let t := e.val * real (Scale.coeff x e)
  have pt : 0 < t := scaled_pos e pos
  have eq : e.strict.trunc x = t := by
    have k := term_eq x e
    rwa [Scale.term,w,sub_zero] at k
  have small := e.strict.symm (e.strict.close x)
  rw [eq] at small
  have z : Infinitesimal ((x-t)/t) := by
    apply infinitesimal_iff.mpr
    intro n
    rw [abs_div,abs_of_pos pt,← mul_div_assoc,div_lt_one pt]
    by_contra! bad
    apply small
    apply (scaled_dom e c).trans
    exact ⟨n,by rw [abs_of_pos pt]; exact bad⟩
  have b : 1 + (x-t)/t = x/t := by
    rw [sub_div,div_self pt.ne',add_sub_cancel]
  refine ⟨e,_,v.symm,pos,z,b.symm ▸ div_pos p pt,?_⟩
  rw [b]
  exact (mul_div_cancel₀ x pt.ne').symm

theorem log_product (add : ∀ a b : Surreal.{u}, candidate (a+b) = candidate a * candidate b)
    {a b : Surreal.{u}} (p : 0 < a) (q : 0 < b) :
    logValue (a*b) = logValue a + logValue b := by
  apply exponential.2.1.injective
  rw [exp_log onto (mul_pos p q),add,exp_log onto p,exp_log onto q]

theorem log_factor (add : ∀ a b : Surreal.{u}, candidate (a+b) = candidate a * candidate b)
    {x : Surreal.{u}} (p : 0 < x) :
    ∃ (e : Scale.{u}) (z : Surreal.{u}), e.val = omegaMap (ind x) ∧
      0 < Scale.coeff x e ∧ Infinitesimal z ∧ 0 < 1 + z ∧
      x = e.val * real (Scale.coeff x e) * (1 + z) ∧
      logValue x = logValue (omegaMap (ind x)) + real (Real.log (Scale.coeff x e)) +
        logValue (1 + z) := by
  obtain ⟨e,z,v,r,i,q,h⟩ := factor_positive p
  refine ⟨e,z,v,r,i,q,h,?_⟩
  conv => lhs; rw [h]
  rw [log_product add (scaled_pos e r) q,log_product add e.pos
    ((map_zero real).symm.trans_lt (real_strict r)),real_log _ r,← v]

end Dissertation.Phase2.Compounds.Exponential
