import SurrealAnalysis.NormalForms.P2CuestaDecomposition
import SurrealAnalysis.NormalForms.P2HahnCuts
import SurrealAnalysis.NestedRank.Prefixes
import SurrealAnalysis.Nested.Nested

/-! Agreement of the coefficient, partial sum and row readings of
ordinary truncation on the surreal quotient, including equality. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Scale (coeff active)
open scoped Classical
variable {s : Series.{u}} {x y : Surreal.{u}} {e d : Scale.{u}} {v : Ordinal.{u}}

theorem refl (x : Surreal.{u}) : Truncation x x := by
  haveI := Scale.small_support x
  let f := equivShrink.{u} (active x)
  obtain ⟨e,_,h⟩ := Scale.between_scales (fun i : PEmpty.{u+1} => i.elim)
    (fun j => (f.symm j).val) (fun i => i.elim)
  refine ⟨e,Scale.coeff_injective ?_⟩
  funext d
  rw [Scale.weak_coeff]
  split
  · rfl
  next b =>
    symm
    by_contra ne
    have t := h (f ⟨d,(d.nonzero_iff).mp ne⟩)
    rw [Equiv.symm_apply_apply] at t
    exact b t

theorem coefficient_cut : Truncation x y ↔ Selectors.Ordinary x y := by
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨e,Scale.weak_coeff y e⟩
  · rintro ⟨e,h⟩
    exact ⟨e,Scale.coeff_injective (funext fun d => (Scale.weak_coeff y e d).trans (h d).symm)⟩

theorem agreement : Truncation x y ↔
    ∀ e ∈ active x, ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = coeff y d := by
  constructor
  · rintro ⟨c,rfl⟩ e h d l
    have ne := (e.nonzero_iff).mpr h
    rw [Scale.weak_coeff] at ne ⊢
    split at ne
    next a => exact if_pos (a.trans_le l)
    next => exact (ne rfl).elim
  intro h
  by_cases p : x = y
  · exact p ▸ refl x
  obtain ⟨c,m,g,_⟩ := Scale.first_nonzero (sub_ne_zero.mpr p)
  refine ⟨c,Scale.coeff_injective ?_⟩
  funext d
  rw [Scale.weak_coeff]
  split
  next l =>
    have a := g d l
    rw [coeff_sub,sub_eq_zero] at a
    exact a.symm
  next l =>
    symm
    by_contra ne
    exact m (by rw [coeff_sub,h d ((d.nonzero_iff).mp ne) c (le_of_not_gt l),sub_self])

theorem convex (x : Surreal.{u}) : Set.OrdConnected {y | Truncation x y} := by
  constructor
  intro a ha b hb y hy
  apply agreement.mpr
  intro e he d l
  have ea := agreement.mp ha e he
  have eb := agreement.mp hb e he
  have ab : Above d a b := fun t m => (ea t (l.trans m.le)).symm.trans (eb t (l.trans m.le))
  have yb := above_interval ab hy.1 hy.2
  have ay : Above d a y := fun t m => (ab t m).trans (yb t m).symm
  exact le_antisymm ((ea _ l).trans_le (monotone_coeff ay hy.1))
    ((monotone_coeff yb hy.2).trans_eq (eb _ l).symm)

theorem pure_downward (h : Truncation x y) (p : PurelyInfinite y) : PurelyInfinite x := by
  apply pure_iff.mpr
  intro e a
  have t := agreement.mp h e a e le_rfl
  exact pure_iff.mp p e ((e.nonzero_iff).mp (t ▸ (e.nonzero_iff).mpr a))

theorem initial (x : Surreal.{u}) : (form x).Initial (nu x) x :=
  Series.initial_iff.mpr (represents_form x)

theorem form_sum (x : Surreal.{u}) : (form x).partialSum (nu x) = x :=
  ((form x).initial_sum _).unique (initial x)

def take (s : Series.{u}) (v : Ordinal.{u}) (l : v ≤ s.size) : Series.{u} where
  size := v
  exponent i := s.exponent ⟨i.val,i.property.trans_le l⟩
  scalar i := s.scalar ⟨i.val,i.property.trans_le l⟩
  decreasing := fun _ _ h => s.decreasing h
  nonzero := fun _ => s.nonzero _

theorem take_scale (l : v ≤ s.size) (i : Set.Iio v) :
    (take s v l).scale i = s.scale ⟨i.val,i.property.trans_le l⟩ := rfl

theorem take_represents (l : v ≤ s.size) (h : s.Initial v x) :
    (take s v l).Represents x := by
  apply Series.initial_iff.mp
  constructor
  · intro i hi
    exact h.at_index ⟨i.val,hi.trans_le l⟩ hi
  · intro d a
    obtain ⟨i,hi,rfl⟩ := h.only d a
    exact ⟨⟨i.val,hi⟩,hi,rfl⟩

theorem form_take (l : v ≤ s.size) (h : s.Initial v x) : form x = take s v l :=
  series_unique (represents_form x) (take_represents l h)

theorem initial_size (l : v ≤ s.size) (h : s.Initial v x) : nu x = v :=
  congrArg Series.size (form_take l h)

theorem initial_trunc (h : s.Initial v x) (b : s.Initial s.size y) (l : v ≤ s.size) :
    Truncation x y := by
  rcases l.eq_or_lt with rfl|l
  · rw [h.unique b]
    exact refl _
  exact ⟨s.scale ⟨v,l⟩,Series.Initial.trunc (i := ⟨v,l⟩) h b l.le⟩

theorem truncate_at (h : s.Initial s.size x) (e : Scale.{u}) :
    ∃ v ≤ s.size, s.Initial v (e.weak.trunc x) := by
  let J := {i : s.Ix | (s.scale i).val ≤ e.val}
  by_cases a : J.Nonempty
  · obtain ⟨i,hi,m⟩ := wellFounded_lt.has_min J a
    refine ⟨i.val,i.property.le,fun j hj => ?_,?_⟩
    · rw [Scale.weak_coeff,if_pos (lt_of_not_ge fun k => m j k hj)]
      exact h.at_index j j.property
    intro d ne
    rw [Scale.weak_coeff] at ne
    split at ne
    next l =>
      obtain ⟨j,_,rfl⟩ := h.only _ ne
      exact ⟨j,(s.reverse j i).mp (lt_of_le_of_lt hi l),rfl⟩
    next => exact (ne rfl).elim
  refine ⟨s.size,le_rfl,fun j _ => ?_,?_⟩
  · rw [Scale.weak_coeff,if_pos (lt_of_not_ge fun k => a ⟨j,k⟩)]
    exact h.at_index _ j.property
  intro d ne
  rw [Scale.weak_coeff] at ne
  split at ne
  next => exact h.only _ ne
  next => exact (ne rfl).elim

theorem truncation_iff_initial : Truncation x y ↔
    nu x ≤ nu y ∧ (form y).Initial (nu x) x := by
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨v,l,h⟩ := truncate_at (initial y) e
    rw [initial_size l h]
    exact ⟨l,h⟩
  · exact fun h => initial_trunc h.2 (initial y) h.1

end Dissertation.Phase2.Truncations
