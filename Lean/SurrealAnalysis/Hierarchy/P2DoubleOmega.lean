import SurrealAnalysis.Hierarchy.P2SignHierarchy
import SurrealAnalysis.Ancestors.P2CompoundClosure

/-! Proposition S5. The increasing example is separated from every
hierarchy level already by its value at the empty word. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_prior)
open Compounds.Syntax

theorem double_omega :
    Generated (fun x : Inputs.{u} 1 => omegaMap (omegaMap (x 0))) ∧
    StrictMono (omegaMap.{u} ∘ omegaMap) ∧
    (∀ x y : Surreal.{u}, Prior x y → Prior (omegaMap (omegaMap x)) (omegaMap (omegaMap y))) ∧
    ∀ a : Ordinal.{u}, omegaMap (omegaMap 0) ≠ Phi a 0 := by
  refine ⟨generated_omega.compose generated_omega,om_strict.comp om_strict,
    fun _ _ h => om_prior (om_prior h),?_⟩
  intro a e
  rw [← phi_base,← Dissertation.B049.emb_zero,canonical_hierarchy.agrees,
    canonical_hierarchy.agrees,canonical_hierarchy.agrees] at e
  have w := toSurreal.injective e
  simp only [phi_zero,opow_zero,opow_one] at w
  rcases (Ordinal.zero_le a).eq_or_lt with rfl|h
  · simp only [phi_zero,opow_zero] at w
    exact one_lt_omega0.ne w.symm
  have k := phi_fixed h 0
  rw [phi_zero,← w] at k
  exact ((isNormal_opow one_lt_omega0).strictMono one_lt_omega0).ne
    ((opow_one _).trans k.symm)

end Dissertation.Phase2.Signs.Veblen
