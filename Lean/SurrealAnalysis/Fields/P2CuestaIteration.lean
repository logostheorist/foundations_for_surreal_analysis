import SurrealAnalysis.Fields.P2CuestaStages

/-!
Iterate the completion starting from the empty set without using a birthday
bound in the recursion. The chosen realization of a fresh section is its
simplest separator. At a successor this implements the tagged order extension.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length)
open Dissertation.B025 (split_value)
open Dissertation.SurdReview (Presents unique_value)

variable {T : Ordinal.{u}}

/-- All simplest realizations of exhaustive sections of S. -/
def inserted (S : Set Surreal.{u}) : Set Surreal.{u} :=
  {x | ∃ c : Cut S, Presents (sides c) x}

theorem point_presents (c : Cut (prior T)) : Presents (sides c) (point c) := by
  rw [(point_spec c).2]
  exact split_value (point_spec c).1.le

theorem inserted_eq (T : Ordinal.{u}) : inserted (prior T) = newDay T := by
  rw [day_as_cuts]
  ext x
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c, unique_value (point_presents c) h⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c, point_presents c⟩

def stage (T : Ordinal.{u}) : Set Surreal.{u} :=
  Ordinal.limitRecOn (C := fun _ => Set Surreal.{u}) T ∅
    (fun _ S => S ∪ inserted S) (fun a _ F => ⋃ b, ⋃ h : b < a, F b h)

theorem stage_zero : stage (0 : Ordinal.{u}) = ∅ := by
  rw [stage, Ordinal.limitRecOn_zero]

theorem stage_succ (T : Ordinal.{u}) :
    stage (Order.succ T) = stage T ∪ inserted (stage T) := by
  rw [stage, Ordinal.limitRecOn_succ]
  rfl

theorem stage_limit (h : T.IsLimit) : stage T = ⋃ U < T, stage U := by
  rw [stage, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

theorem stage_eq (T : Ordinal.{u}) : stage T = prior T := by
  refine Ordinal.limitRecOn (C := fun a => stage a = prior a) T ?_ ?_ ?_
  · exact stage_zero.trans prior_zero.symm
  · intro T ih
    rw [stage_succ, ih, inserted_eq]
    exact (through_eq T).symm
  · intro T h ih
    rw [stage_limit h, prior_limit h]
    exact Set.iUnion_congr fun U => Set.iUnion_congr fun hU => ih U hU

theorem stage_small (T : Ordinal.{u}) : Small.{u} (stage T) := by
  rw [stage_eq]
  exact prior_small T

theorem stage_strict {T U : Ordinal.{u}} (h : T < U) : stage T ⊂ stage U := by
  rw [stage_eq, stage_eq]
  exact prior_strict h

theorem stage_covers : (⋃ T : Ordinal.{u}, stage T) = Set.univ :=
  (Set.iUnion_congr stage_eq).trans cover_prior

theorem stage_inserts (T : Ordinal.{u}) :
    inserted (stage T) = {x | length x = T} := by
  rw [stage_eq, inserted_eq, newDay_eq]

theorem stage_successor (T : Ordinal.{u}) :
    ∃ e : Completion (stage T) ≃o stage (Order.succ T),
      (∀ x : stage T, (e (.old x)).val = x.val) ∧
      ∀ c : Cut (stage T), Presents (sides c) (e (.fresh c)).val := by
  rw [stage_eq, stage_eq]
  exact ⟨successorIso T, fixes_old, point_presents⟩

end Dissertation.Phase2.Cuesta
