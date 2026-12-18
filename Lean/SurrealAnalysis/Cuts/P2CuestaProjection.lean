import SurrealAnalysis.Cuts.P2CuestaFilling
import SurrealAnalysis.Cuts.P2CuestaConway

/-! The full realization predicate and its individual set-sized traces.
Restricting the predicate differs from restricting its presenting sides. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length)
open Dissertation.B025 Dissertation.SurdReview
variable {A : Sides.{u}} {x y : Surreal.{u}} {T U : Ordinal.{u}}

theorem proper_realizations (s : Separated A) [Small.{u} A.L] [Small.{u} A.R] :
    ¬ Small.{u} (realizations A) := by
  obtain ⟨x,h,_⟩ := small_value s
  let B : Sides.{u} := ⟨insert x A.L,A.R⟩
  have b : Separated B := by
    rintro l (e|m) r hr
    · exact (show l = x from e).trans_lt (h.1.2 _ hr)
    · exact s _ m _ hr
  haveI : Small.{u} B.L := by
    change Small.{u} (insert x A.L : Set Surreal)
    infer_instance
  haveI : Small.{u} B.R := inferInstanceAs (Small.{u} A.R)
  obtain ⟨y,k,_⟩ := small_value b
  exact proper_interval h.1 ⟨fun _ hl => k.1.1 _ (.inr hl),k.1.2⟩ (k.1.1 _ (.inl rfl))

theorem singleton_realizations (x : Surreal.{u}) : realizations (strict x) = {x} :=
  Set.ext (fun _ => strict_between)

theorem strict_large (x : Surreal.{u}) : ¬ (Small.{u} (strict x).L ∧ Small.{u} (strict x).R) := by
  rintro ⟨l,r⟩
  have n := proper_realizations (separated (strict_value x).1)
  rw [singleton_realizations] at n
  exact n inferInstance

def projection (A : Sides.{u}) (T : Ordinal.{u}) := realizations A ∩ prior T

theorem projection_small (A : Sides.{u}) (T : Ordinal.{u}) :
    Small.{u} (projection A T) := Dissertation.B025.stage_small _ T (fun _ h => h.2)

theorem projection_mem_iff (p : Presents A x) (T : Ordinal.{u}) :
    (projection A T).Nonempty ↔ length x < T :=
  ⟨fun ⟨y,h,k⟩ => (p.2 y h).trans_lt k,fun h => ⟨x,p.1,h⟩⟩

theorem projection_through (p : Presents A x) : projection A (Order.succ (length x)) = {x} := by
  ext y
  constructor
  · rintro ⟨a,b⟩
    by_contra ne
    exact (prior_shorter (show Prior x y from ⟨simplest p a,Ne.symm ne⟩)).not_le
      (Order.lt_succ_iff.1 b)
  · rintro rfl
    exact ⟨p.1,Order.lt_succ (length y)⟩

theorem projection_restrict (A : Sides.{u}) (h : T ≤ U) :
    projection A U ∩ prior T = projection A T :=
  Set.ext (fun _ => ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,prior_mono h b⟩,b⟩⟩)

theorem realization_ext : ∀ B : Sides.{u},
    realizations A = realizations B ↔ ∀ T, projection A T = projection B T := by
  intro B
  constructor
  · intro h T
    rw [projection,projection,h]
  intro h
  ext y
  let T := Order.succ (length y)
  have i (A : Sides.{u}) : y ∈ projection A T ↔ y ∈ realizations A :=
    ⟨fun m => m.1,fun m => ⟨m,Order.lt_succ (length y)⟩⟩
  rw [← i,← i B,h]

end Dissertation.Phase2.Cuesta
