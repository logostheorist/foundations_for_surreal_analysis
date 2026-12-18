import SurrealAnalysis.Exponential.P2ExpReal
import SurrealAnalysis.NormalForms.P2Ressayre

/-! Definition of the logarithmic maximum given a Ressayre form.
Only the support of this input needs to be in the exponential image. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Compounds.Exponential

variable {x : Surreal.{u}}

theorem maximum_given (n : x ≠ 0)
    (represented : ∀ m ∈ support x, ∃ a, PurelyInfinite a ∧ candidate a = m) :
    ∃! a, IsGreatest {b | PurelyInfinite b ∧ candidate b ∈ support x} a := by
  obtain ⟨h,l⟩ := leading_scale n
  obtain ⟨a,p,e⟩ := represented _ h
  have g : IsGreatest {b | PurelyInfinite b ∧ candidate b ∈ support x} a := by
    refine ⟨⟨p,by rwa [e]⟩,?_⟩
    intro b hb
    exact exponential.2.1.le_iff_le.mp ((l hb.2).trans_eq e.symm)
  exact ⟨a,g,fun _ u => u.unique g⟩

theorem coefficient_maximum (n : x ≠ 0) (r : Surreal.{u} → ℝ)
    (support_eq : ∀ m, m ∈ support x ↔ ∃ a, PurelyInfinite a ∧ r a ≠ 0 ∧ candidate a = m) :
    ∃! a, IsGreatest {b | PurelyInfinite b ∧ r b ≠ 0} a := by
  have h : {b | PurelyInfinite b ∧ r b ≠ 0} =
      {b | PurelyInfinite b ∧ candidate b ∈ support x} := by
    ext b
    constructor
    · exact fun g => ⟨g.1,(support_eq _).mpr ⟨b,g.1,g.2,rfl⟩⟩
    intro g
    obtain ⟨a,_,p,e⟩ := (support_eq _).mp g.2
    exact ⟨g.1,exponential.2.1.injective e ▸ p⟩
  rw [h]
  apply maximum_given n
  intro m hm
  obtain ⟨a,p,_,e⟩ := (support_eq _).mp hm
  exact ⟨a,p,e⟩

end Dissertation.Phase2.NormalForm
