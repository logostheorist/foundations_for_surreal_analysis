import SurrealAnalysis.BirthdayFields.P2CuestaCardinalFields
import SurrealAnalysis.BirthdayFields.P2OrdinalCutoffs

/-! The strict birthday cut at an uncountable initial ordinal. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Cardinal Dissertation.Phase2.Signs.Facts
open Dissertation.Phase2.Witness.Hull (RootClosed)
variable {K : Cardinal.{u}}

theorem strict_roots (h : ℵ₀ < K) : RootClosed (strictField h) := by
  intro p nz over x e
  obtain ⟨_,lt,inf,a⟩ := common_bound h p.support p.coeff over
  exact (mem_strict h x).mpr (((mem_cardinalField inf x).mp
    (cardinal_roots inf p nz a x e)).trans_lt lt)

theorem strict_real_closed (h : ℵ₀ < K) : OrderedClosed.{v} (strictField h) :=
  maximal_of_initial (epsilon_initial (strict_height h)) (strict_roots h)

end Dissertation.Phase2.Cuesta.Ehrlich
