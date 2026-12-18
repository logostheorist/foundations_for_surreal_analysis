import SurrealAnalysis.Transfer.P2WitnessLanguage
import SurrealAnalysis.Theories.P2WitnessFragment

/-! Finite consistency to an actual non-elementary embedding.
The ultrapower has the same universe and complete theory as the
source. Its elementary diagonal is distinct from the embedding
which moves the named parameter into the new existential locus. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Filter ClusterH

def ModelCompleteAt {L : Language.{u,u}} (S : L.Theory) :=
  ∀ (A B : Type u) [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
    A ⊨ S → B ⊨ S → ∀ f : A ↪[L] B, Elementary f

variable {L : Language.{u,u}} {A : Type u} [L.Structure A] [Nonempty A]

def FiniteMove (x : A) (φ : L.Formula (Fin 1)) :=
  ∀ s : Finset (ClusterH.Test L A), ∃ p : A → A,
    (∀ d ∈ s, Holds p d) ∧ φ.Realize (fun _ => p x)

theorem non_elementary {x : A} {φ : L.Formula (Fin 1)}
    (absent : ¬ φ.Realize (fun _ => x)) (localData : FiniteMove x φ) :
    ∃ f : A ↪[L] B064.Ext L A, φ.Realize (fun _ => f x) ∧ ¬ Elementary f := by
  classical
  choose p hp using localData
  let U := fine (Finset (ClusterH.Test L A))
  obtain ⟨i,hi⟩ := eventual_embedding (L := L) U p
    (fun t => (above ({t} : Finset (ClusterH.Test L A))).mono fun s hs =>
      (hp s).1 t (hs (Finset.mem_singleton_self _)))
  have a : φ.Realize (fun _ => i x) := by
    simp only [hi]
    exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => A) φ
      (fun _ s => p s x)).mpr (Eventually.of_forall fun s => (hp s).2)
  refine ⟨i,a,?_⟩
  rintro ⟨e,h⟩
  apply absent
  apply (e.map_formula φ (fun _ => x)).mp
  simpa only [Function.comp_def,h] using a

theorem extension_models (S : L.Theory) (p : A ⊨ S) : B064.Ext L A ⊨ S :=
  (Theory.model_iff _).mpr fun σ h =>
    ((diag L A _).map_sentence _).mp ((Theory.model_iff _).mp p σ h)

theorem not_model_complete {x : A} {φ : L.Formula (Fin 1)}
    (absent : ¬ φ.Realize (fun _ => x)) (localData : FiniteMove x φ)
    (S : L.Theory) (p : A ⊨ S) : ¬ ModelCompleteAt S := by
  obtain ⟨f,_,k⟩ := non_elementary absent localData
  haveI : Nonempty (B064.Ext L A) := ⟨f (Classical.arbitrary _)⟩
  exact fun h => k (h _ _ p (extension_models _ p) f)

namespace Naturals

def RealMoves :=
  ∀ s : Finset (ClusterH.Test language.{u+1} base.{u}),
    ∃ p : base.{u} → ℝ, ∀ d ∈ s, Holds (inc.{u} ∘ p) d

theorem finite_move (h : RealMoves.{u}) :
    FiniteMove distinguished.{u} aboveMark.{u+1} := by
  intro s
  obtain ⟨p,q⟩ := h s
  exact ⟨_,q,above_real _⟩

theorem failed_reflection (h : RealMoves.{u}) :
    ∃ f : base.{u} ↪[language.{u+1}] B064.Ext language.{u+1} base.{u},
      aboveMark.{u+1}.Realize (fun _ => f distinguished) ∧ ¬ Elementary f :=
  non_elementary no_above (finite_move h)

theorem all_theories (h : RealMoves.{u}) (S : language.{u+1}.Theory)
    (p : base.{u} ⊨ S) : ¬ ModelCompleteAt S :=
  not_model_complete no_above (finite_move h) S p

theorem complete_and_fragment (h : RealMoves.{u}) :
    ¬ ModelCompleteAt (language.{u+1}.completeTheory base.{u}) ∧
    ¬ ModelCompleteAt (trueFragment language.{u+1} base.{u}) :=
  ⟨all_theories h _ ((Theory.model_iff _).mpr fun _ p => mem_completeTheory.mp p),
    all_theories h _ (self_fragment _ _)⟩

end Naturals
end Dissertation.Phase2.Witness
