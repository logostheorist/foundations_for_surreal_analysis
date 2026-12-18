import SurrealAnalysis.Exponential.P2ExpSeries
import SurrealAnalysis.Nested.P2NestedExp

/-! Theorems 7 and 8 from just the purely infinite exponential identity. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open NormalForm Cuesta Compounds.Exponential Dissertation.SurdReview
open Dissertation.B045 Dissertation.B047 Dissertation.B025
variable {x y : Surreal.{u}}

theorem pure_series (s : Series.{u}) : PurelyInfinite s.total ↔ s.PureInput := by
  unfold PurelyInfinite
  rw [support_eq s.represents_total]
  constructor
  · intro p i
    obtain ⟨a,h,k⟩ := p _ ⟨i,rfl⟩
    exact (Dissertation.CutReview.om_strict.injective k).symm ▸ h
  rintro p _ ⟨i,rfl⟩
  exact ⟨_,p i,rfl⟩

theorem total_form (x : Surreal.{u}) : (form x).total = x := form_sum x

theorem exponential_data (law : Series.ExpFormula.{u}) : ExpData candidate.{u} := by
  refine ⟨exponential.2.1,at_zero,fun y => ?_⟩
  constructor
  · rintro ⟨x,p,rfl⟩
    have q := (pure_series (form x)).mp (by rwa [total_form])
    have t := law (form x) q
    rw [total_form] at t
    obtain ⟨e,h⟩ := Dissertation.B047.onto ((form x).pushG q).total
    exact ⟨e,by rw [t,← h,scale_value]⟩
  rintro ⟨e,rfl⟩
  let s := form (power e)
  refine ⟨s.pushH.total,(pure_series _).mpr s.pureH,?_⟩
  rw [law _ s.pureH,Series.gh]
  exact (congrArg omegaMap (total_form _)).trans (scale_value _)

theorem take_total (s : Series.{u}) (v : Ordinal.{u}) (l : v ≤ s.size) :
    (take s v l).total = s.partialSum v :=
  unique_value (take s v l).represents_total (take_represents l (s.initial_sum v))

theorem trunc_exp (law : Series.ExpFormula.{u}) (t : Truncation x y) (p : PurelyInfinite y) :
    Extends (candidate x) (candidate y) := by
  obtain ⟨l,h⟩ := truncation_iff_initial.mp t
  have q := (pure_series (form y)).mp (by rwa [total_form])
  have a : (take (form y) (nu x) l).PureInput := fun i => q ⟨i.val,i.property.trans_le l⟩
  have b : (take (form y) (nu x) l).total = x :=
    NormalForm.unique_value (take _ _ l).represents_total (take_represents l h)
  have k := law _ a
  rw [b] at k
  have j := law _ q
  rw [total_form] at j
  rw [k,j]
  apply omega_prefix
  apply truncation_prefix
  let s := (form y).pushG q
  change Truncation (take s (nu x) l).total s.total
  rw [take_total]
  exact initial_trunc (s.initial_sum _) (s.initial_sum _) l

end Dissertation.Phase2.Truncations
