import SurrealAnalysis.Transfer.P2FieldRays

/-! Applications in the marked language. Elementarity is only required
of the real inclusion in the field graph reduct. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language

structure FieldInputs : Prop where
  inclusion : ∃ j : ℝ ↪ₑ[fieldGraph] base.{u}, ∀ t, j t = inc t
  choice : FieldChoice.{u+1}
  minimal : FieldMinimal

theorem FieldInputs.transfer (h : FieldInputs.{u}) : FieldTransfer.{u} := by
  obtain ⟨j,e⟩ := h.inclusion
  exact field_transfer j e

theorem FieldInputs.selection (h : FieldInputs.{u}) : RaySelection base.{u} :=
  ray_selection h.choice h.minimal _

theorem field_obstruction (h : FieldInputs.{u}) :
    ¬ ModelCompleteAt (language.{u+1}.completeTheory base.{u}) ∧
    ¬ ModelCompleteAt (trueFragment language.{u+1} base.{u}) :=
  obstruction h.transfer (tame_of_ray h.selection)

theorem field_incompatible (h : FieldInputs.{u}) :
    ∃ i j : base.{u} ↪[language.{u+1}] Extension.{u},
      ∀ (D : Type v) [language.{u+1}.Structure D],
      D ⊨ sentence exclude.{u+1} →
      ∀ f g : Extension.{u} ↪[language.{u+1}] D, ¬ ∀ x, f (i x) = g (j x) :=
  incompatible h.transfer h.selection

theorem field_no_alignment (t : FieldInputs.{u})
    (D : Type v) [language.{u+1}.Structure D]
    (h : D ⊨ language.{u+1}.completeTheory base.{u} ∨ D ⊨ trueFragment language.{u+1} base.{u})
    (univ : Nonempty (Extension.{u} ↪[language.{u+1}] D)) :
    ¬ ∀ a b : base.{u} ↪[language.{u+1}] D, ∃ σ : D ≃[language.{u+1}] D, ∀ x, σ (a x) = b x :=
  no_alignment t.transfer t.selection D h univ

end Dissertation.Phase2.Witness.Naturals
