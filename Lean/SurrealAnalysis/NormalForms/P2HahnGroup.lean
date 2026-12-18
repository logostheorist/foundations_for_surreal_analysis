import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.RingTheory.HahnSeries.Addition
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Real.Basic

/-! Hahn groups for an arbitrary ordered carrier. Keep the support
universe independent of the exponent universe. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Hahn
open Ordinal HahnSeries
open scoped Classical
variable {S : Type v} [LinearOrder S]

abbrev Series (S : Type v) [LinearOrder S] := HahnSeries Sᵒᵈ ℝ

def group (S : Type v) [LinearOrder S] : AddSubgroup (Series S) where
  carrier := {x | Small.{u} x.support}
  zero_mem' := by change Small.{u} (0 : Series S).support; rw [support_zero]; infer_instance
  add_mem' := by
    intro x y hx hy
    have : Small.{u} x.support := hx
    have : Small.{u} y.support := hy
    exact small_subset (support_add_subset (x := x) (y := y))
  neg_mem' := by
    intro x hx
    change Small.{u} (-x).support
    rw [support_neg]
    exact hx

def unit (s : S) : Series S := single (OrderDual.toDual s) 1

theorem cross_section (s : S) : unit s ∈ group.{u} S := by
  change Small.{u} (unit s).support
  rw [unit,support_single_of_ne one_ne_zero]
  infer_instance

variable (x : Series S)

instance supportOrder : IsWellOrder x.support (· < ·) := by
  letI : IsWellFounded x.support (· < ·) := ⟨x.isWF_support⟩
  exact ⟨⟩

/-- An ordinal enumeration, even when the ambient carrier is large. -/
theorem enumerate (h : x ∈ group.{u} S) :
    ∃ β : Ordinal.{u}, Nonempty (Set.Iio β ≃o x.support) := by
  letI : Small.{u} x.support := h
  let e := RelIso.preimage (equivShrink.{u} x.support).symm (· < ·)
  letI := e.toRelEmbedding.isWellOrder
  exact ⟨_,⟨OrderIso.ofRelIsoLT ((enum _).trans e)⟩⟩

def take (β : Ordinal.{u}) (e : Set.Iio β ≃o x.support) (γ : Ordinal.{u}) :
    Series S where
  coeff s := if h : s ∈ x.support then
      if (e.symm ⟨s,h⟩).val < γ then x.coeff s else 0
    else 0
  isPWO_support' := by
    apply x.isPWO_support.mono
    intro s h
    by_contra no
    exact h (dif_neg no)

variable {x} {β : Ordinal.{u}} (e : Set.Iio β ≃o x.support)

theorem take_coeff (γ : Ordinal.{u}) (i : Set.Iio β) :
    (take x β e γ).coeff (e i).val = if i.val < γ then x.coeff (e i).val else 0 := by
  simp only [take,dif_pos (e i).property]
  rw [show (⟨(e i).val,(e i).property⟩ : x.support) = e i from rfl,OrderIso.symm_apply_apply]

theorem take_small (γ : Ordinal.{u}) : take x β e γ ∈ group.{u} S := by
  have : Small.{u} x.support := small_of_injective e.symm.injective
  apply small_subset (s := x.support)
  intro s h
  by_contra no
  exact h (dif_neg no)

theorem empty : take x β e 0 = 0 := by
  apply HahnSeries.ext
  funext s
  by_cases h : s ∈ x.support
  · simp [take,h]
  exact dif_neg h

theorem full : take x β e β = x := by
  apply HahnSeries.ext
  funext s
  by_cases h : s ∈ x.support
  · exact (dif_pos h).trans (if_pos (e.symm ⟨s,h⟩).property)
  exact (dif_neg h).trans (not_ne_iff.mp h).symm

def CrossSectional (G : AddSubgroup (Series S)) := ∀ s, unit s ∈ G

def TruncationClosed (G : AddSubgroup (Series S)) :=
  ∀ y ∈ G, ∀ δ : Ordinal.{u}, ∀ d : Set.Iio δ ≃o y.support,
    ∀ γ ≤ δ, take y δ d γ ∈ G

theorem closed (S : Type v) [LinearOrder S] :
    CrossSectional (group.{u} S) ∧ TruncationClosed.{u} (group.{u} S) :=
  ⟨cross_section,fun _ _ _ d γ _ => take_small d γ⟩

end Dissertation.Phase2.Hahn
