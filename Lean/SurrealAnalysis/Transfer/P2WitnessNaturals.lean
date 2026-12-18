import SurrealAnalysis.Transfer.P2WitnessLimit
import SurrealAnalysis.Runs.P2SignReal
import SurrealAnalysis.Transfer.Avoidance

/-! Proposition N. The unit-height grid extension is the characteristic
function of the standard naturals. All real and rank calculations are
on the Conway quotient. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open Dissertation.SurdReview Dissertation.B060 Dissertation.Selectors
open Dissertation.Phase2.Compounds.Grid Dissertation.Phase2.Cuesta
open scoped Classical

def P : Surreal.{u} → Surreal.{u} := B064.mark 1

theorem mark_iff {K : Type*} [LinearOrderedField K] (x : K) :
    B064.mark 1 x = 1 ↔ ∃ n : ℕ, x = n := by
  simp [B064.mark]

theorem grid (x : Inputs.{u} 1) : P (x 0) = extension (fun _ => 1) x := by
  by_cases h : ∃ n : ℕ, x 0 = n
  · obtain ⟨n,h⟩ := h
    have xeq : x = point (fun _ => n) :=
      funext fun i => (congrArg x (Subsingleton.elim i 0)).trans h
    rw [show P (x 0) = 1 from (mark_iff _).mpr ⟨n,h⟩,xeq,on_grid,Nat.cast_one]
  rw [P,B064.mark,if_neg h,off_grid]
  rintro ⟨n,rfl⟩
  exact h ⟨_,rfl⟩

theorem generated_P : Compounds.Syntax.Generated (liftOne P.{u}) := by
  rw [show liftOne P.{u} = extension (fun _ => 1) from funext grid]
  exact Compounds.Syntax.generated_grid _

theorem displayed (x : Surreal.{u}) :
    Presents ⟨{z | ∃ n : ℕ, z = step (x-n)*step (n-x)-1},∅⟩ (P x) := by
  let q : Lattice 1 → ℕ := fun _ => 1
  let a : Inputs 1 := fun _ => x
  have e (i : Index q) : option q i a = step (x-i.1 0)*step (i.1 0-x)-1 := by
    have l : i.2.val = 0 := (congrArg Fin.val (Subsingleton.elim (α := Fin 1) i.2 0))
    simp [option,l,indicator,weight,List.finRange,a]
  have l : (sides q a).L = {z | ∃ n : ℕ, z = step (x-n)*step (n-x)-1} := by
    ext z
    exact ⟨fun ⟨i,h⟩ => ⟨i.1 0,h.symm.trans (e _)⟩,
      fun ⟨n,h⟩ => ⟨⟨fun _ => n,(0 : Fin 1)⟩,(e _).trans h.symm⟩⟩
  rw [← l,show P x = extension q a from grid a]
  exact evaluates _ _

theorem in_epsilon (x : Surreal.{u}) (γ : Ordinal.{u}) : length (P x) < eps γ := by
  rw [show P x = extension (fun _ => 1) (fun _ : Fin 1 => x) from grid (fun _ : Fin 1 => x)]
  exact epsilon_output _ _ _

theorem ranks : VR P.{u} = 0 ∧ BVR P.{u} = 0 := by
  have h : BVR P.{u} ≤ 0 :=
    (uniform_iff _ 0).mpr fun γ x _ => by simpa only [zero_add] using in_epsilon x γ
  exact ⟨((bridge _).1.trans h).antisymm bot_le,h.antisymm bot_le⟩

theorem real_mark (x : ℝ) : P (real.{u} x) = real (B064.mark 1 x) := by
  have h : (∃ n : ℕ, real.{u} x = n) ↔ ∃ n : ℕ, x = n := by
    refine exists_congr fun n => ?_
    rw [← map_natCast real.{u} n,real.injective.eq_iff]
  simp [P,B064.mark,h,apply_ite real]

theorem real_step (x : ℝ) : step (real.{u} x) = real (B064.step x) := by
  have h : real.{u} x < 0 ↔ x < 0 := by
    rw [← map_zero real.{u},real_strict.lt_iff_lt]
  simp [step,B064.step,h,apply_ite real]

theorem omega_in_epsilon (γ : Ordinal.{u}) : Ordinal.omega0 < eps γ := by
  have h : 1 < eps γ := one_lt_phi zero_lt_one γ
  simpa only [Ordinal.opow_one,eps_omega_fixed] using
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h

theorem no_mark_above_omega {x : Surreal.{u}} (h : P x = 1) :
    x < Ordinal.toSurreal Ordinal.omega0 := by
  obtain ⟨n,rfl⟩ := (mark_iff x).mp h
  rw [← nat_embedding]
  exact Ordinal.toSurreal.strictMono (Ordinal.nat_lt_omega0 _)

end Dissertation.Phase2.Witness.Naturals
