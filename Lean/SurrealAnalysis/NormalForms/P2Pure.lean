import SurrealAnalysis.NormalForms.P2CoefficientOrder

/-! A pure scaled real, constructed by all its dyadic tests in one scale. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Scale (coeff)
variable (e : Scale.{u}) (r : ℝ)

def bracket (x : Surreal.{u}) : Sides.{u} :=
  ⟨Set.range (fun q : {q : Dyad // q.value < r} => x + q.val.scaled e),
   Set.range (fun q : {q : Dyad // r < q.value} => x + q.val.scaled e)⟩

theorem bracket_iff {x y : Surreal.{u}} (h : coeff x e = 0) :
    Between (bracket e r x) y ↔ Above e y x ∧ coeff y e = r := by
  rw [← bracket_test h]
  constructor
  · intro a
    exact ⟨fun q hq => a.1 _ ⟨⟨q,hq⟩,rfl⟩,fun q hq => a.2 _ ⟨⟨q,hq⟩,rfl⟩⟩
  · rintro ⟨l,b⟩
    constructor
    · rintro _ ⟨q,rfl⟩
      exact l _ q.property
    · rintro _ ⟨q,rfl⟩
      exact b _ q.property

theorem bracket_separated (x : Surreal.{u}) (h : coeff x e = 0) :
    Separated (bracket e r x) := by
  rintro _ ⟨q,rfl⟩ _ ⟨s,rfl⟩
  apply compare_coeff (e := e)
    (fun d a => (scaled_above _ _ _ d a).trans (scaled_above _ _ _ d a).symm)
  rw [scaled_at _ _ _ h,scaled_at _ _ _ h]
  exact q.property.trans s.property

theorem pure_exists : ∃ y, Presents (bracket e r 0) y := by
  haveI : Small.{u} (bracket e r 0).L := small_range _
  haveI : Small.{u} (bracket e r 0).R := small_range _
  exact (small_value (bracket_separated e r 0 (coeff_zero e))).exists

def pure : Surreal.{u} := (pure_exists e r).choose

theorem pure_cut : Presents (bracket e r 0) (pure e r) := (pure_exists e r).choose_spec

theorem pure_coeff (d : Scale.{u}) :
    coeff (pure e r) d = if e.val = d.val then r else 0 := by
  have h := (bracket_iff e r (coeff_zero e)).mp (pure_cut e r).1
  have a : Between (bracket e r 0) (Scale.term (pure e r) e) := by
    apply (bracket_iff e r (coeff_zero e)).mpr
    constructor
    · intro t l
      rw [Scale.term_coeff,if_neg l.ne,coeff_zero]
    · rw [Scale.term_coeff,if_pos rfl,h.2]
  have eq := Dissertation.SurdReview.unique_value (pure_cut e r) (show Presents (bracket e r 0)
      (Scale.term (pure e r) e) from ⟨a,fun z b => by
        have eq : e.weak.trunc (pure e r) = 0 :=
          (above_iff.mp h.1).trans (e.weak.trunc_zero e.weak.zero)
        rw [Scale.term,eq,sub_zero]
        exact (e.strict.shorter _).trans ((pure_cut e r).2 z b)⟩)
  conv => lhs; rw [eq]
  rw [Scale.term_coeff]
  split
  next v => rw [← Scale.ext_val v,h.2]
  · rfl

theorem pure_zero : pure e 0 = 0 := by
  apply Scale.coeff_injective
  funext d
  rw [pure_coeff,coeff_zero,ite_self]

theorem pure_one : pure e 1 = e.val := by
  apply Scale.coeff_injective
  funext d
  rw [pure_coeff]
  have h := Scale.term_coeff e.val e d
  rw [Scale.self_term] at h
  rw [h]
  split
  next v => rw [← Scale.ext_val v,Scale.coeff_one]
  · rfl

end Dissertation.Phase2.NormalForm
