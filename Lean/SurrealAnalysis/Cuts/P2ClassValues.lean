import SurrealAnalysis.Cuts.P2CuestaProjection
import SurrealAnalysis.Uniformity.P2CompoundClasses

/-! Equality on inhabited cut presentations, and the effect of restricting to a tree.
No smallness is assumed for either side unless specified. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Projections
open Dissertation.B060 (length)
open Dissertation.B025 Dissertation.SurdReview Cuesta

abbrev Presentation := {A : Sides.{u} // (realizations A).Nonempty}

def value (c : Presentation.{u}) : Surreal.{u} := (exists_value c.property).choose

theorem spec (c : Presentation.{u}) : Presents c.val (value c) :=
  (exists_value c.property).choose_spec.1

def standard (x : Surreal.{u}) : Presentation.{u} :=
  ⟨canonical x,x,(canonical_presents x).1⟩

@[simp] theorem standard_value (x : Surreal.{u}) : value (standard x) = x :=
  unique_value (spec _) (canonical_presents x)

def agreement : Setoid Presentation.{u} := Setoid.ker (fun c => realizations c.val)
def numerical : Setoid Presentation.{u} := Setoid.ker value

theorem closure_iff (c d : Presentation.{u}) :
    close c.val = close d.val ↔ agreement.r c d :=
  (recover (spec c).1).trans Set.ext_iff.symm

theorem trace_iff (c d : Presentation.{u}) :
    agreement.r c d ↔ ∀ T, projection c.val T = projection d.val T :=
  realization_ext d.val

theorem forget (c d : Presentation.{u}) (h : agreement.r c d) : numerical.r c d := by
  have e := close_value.mpr (spec c)
  rw [(closure_iff c d).mpr h] at e
  exact unique_value e (close_value.mpr (spec d))

theorem timely_iff_agreement (c d : Presentation.{u})
    (a : Timely c.val (value c)) (b : Timely d.val (value d)) :
    numerical.r c d ↔ agreement.r c d :=
  (timely_eq (spec c) (spec d) a b).trans (closure_iff c d)

def readValue : Quotient agreement.{u} → Surreal.{u} :=
  Quotient.lift value forget

def identify : Quotient numerical.{u} ≃ Surreal.{u} where
  toFun := Quotient.lift value (fun _ _ h => h)
  invFun x := Quotient.mk _ (standard x)
  left_inv := Quotient.ind fun c => Quotient.sound (standard_value (value c))
  right_inv := standard_value

/-- The earliest occupied layer singles out one representative. -/
theorem first (c : Presentation.{u}) :
    IsLeast {t | (projection c.val (Order.succ t)).Nonempty} (length (value c)) ∧
    projection c.val (Order.succ (length (value c))) = {value c} := by
  refine ⟨⟨?_,fun t h => Order.lt_succ_iff.mp ((projection_mem_iff (spec c) _).mp h)⟩,
    projection_through (spec c)⟩
  exact (projection_mem_iff (spec c) _).mpr (Order.lt_succ _)

/-- Restricting an arbitrary class of presentations by the existence of any
early separator yields precisely the early part of its numerical image. -/
theorem restrict_values (C : Set Presentation.{u}) (T : Ordinal.{u}) :
    value '' {c ∈ C | (projection c.val T).Nonempty} = value '' C ∩ prior T := by
  ext x
  constructor
  · rintro ⟨c,⟨a,h⟩,rfl⟩
    exact ⟨⟨c,a,rfl⟩,(projection_mem_iff (spec c) T).mp h⟩
  rintro ⟨⟨c,a,rfl⟩,h⟩
  exact ⟨c,⟨a,(projection_mem_iff (spec c) T).mpr h⟩,rfl⟩

theorem values_small (C : Set Presentation.{u}) (T : Ordinal.{u})
    (h : ∀ c ∈ C, (projection c.val T).Nonempty) : Small.{u} (value '' C) := by
  apply Dissertation.B025.stage_small _ T
  rintro _ ⟨c,hc,rfl⟩
  exact (projection_mem_iff (spec c) _).mp (h c hc)

theorem traces_small (C : Set Presentation.{u}) (T : Ordinal.{u}) :
    Small.{u} ((fun c : Presentation => projection c.val T) '' C) := by
  letI := prior_small T
  apply small_of_injective.{u} (f := fun a : ((fun c : Presentation => projection c.val T) '' C) =>
    {x : prior T | x.val ∈ a.val})
  have bound (a : ((fun c : Presentation => projection c.val T) '' C)) : a.val ⊆ prior T := by
    obtain ⟨_,⟨c,_,rfl⟩⟩ := a
    exact Set.inter_subset_right
  intro a b h
  apply Subtype.ext
  ext x
  exact ⟨fun m => (Set.ext_iff.mp h ⟨x,bound a m⟩).mp m,
    fun m => (Set.ext_iff.mp h ⟨x,bound b m⟩).mpr m⟩

end Dissertation.Phase2.Projections
