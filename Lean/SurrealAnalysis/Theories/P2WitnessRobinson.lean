import SurrealAnalysis.Theories.P2WitnessAmalgam

/-! Robinson's test without building the interleaved chains.
Over the smaller model, the larger embeds in an elementary extension.
Induct on formulas simultaneously over all embeddings of models,
using that factorization for the reverse universal implication. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language
variable {L : Language.{u,u}} {S : L.Theory}

def AllEC (S : L.Theory) :=
  ∀ (A B : Type u) [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
    A ⊨ S → B ⊨ S → ∀ f : A ↪[L] B, ExistentiallyClosed f

theorem robinson_agreement (ec : AllEC S) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ (A B : Type u) [L.Structure A] [L.Structure B] [Nonempty A] [Nonempty B],
      A ⊨ S → B ⊨ S → ∀ (f : A ↪[L] B) (x : Fin n → A),
      φ.Realize default (f ∘ x) ↔ φ.Realize default x := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  | equal a b =>
    intro A B _ _ _ _ _ _ f x
    have t := atomic_agreement f (BoundedFormula.IsAtomic.equal a b) default x
    rwa [Unique.eq_default (f ∘ (default : Empty → A))] at t
  | rel r ts =>
    intro A B _ _ _ _ _ _ f x
    have t := atomic_agreement f (BoundedFormula.IsAtomic.rel r ts) default x
    rwa [Unique.eq_default (f ∘ (default : Empty → A))] at t
  | imp p q hp hq =>
    intro A B _ _ _ _ m n f x
    rw [BoundedFormula.realize_imp,BoundedFormula.realize_imp,hp A B m n f x,hq A B m n f x]
  | all p ih =>
    intro A B _ _ _ _ m n f x
    rw [BoundedFormula.realize_all,BoundedFormula.realize_all]
    constructor
    · intro h y
      apply (ih A B m n f _).mp
      rw [Fin.comp_snoc]
      exact h _
    · intro h y
      obtain ⟨M,s,k,t,g,e,comp,_⟩ := strong_amalgam (FirstOrder.Language.Embedding.refl L A)
        (ec A B m n f) m
      have a := (e.map_boundedFormula p.all default x).mpr (BoundedFormula.realize_all.mpr h)
      rw [Unique.eq_default (e ∘ (default : Empty → A)),BoundedFormula.realize_all] at a
      apply (ih B M n t g _).mp
      rw [Fin.comp_snoc,← Function.comp_assoc,
        show (g : B → M) ∘ (f : A → B) = e from funext comp]
      exact a _

theorem robinson : ModelCompleteAt S ↔ AllEC S := by
  refine ⟨fun p _ _ _ _ _ _ m n f => elementary_ec (p _ _ m n f),?_⟩
  intro ec A B _ _ _ _ m n f
  refine ⟨f.toElementaryEmbedding ?_,fun _ => rfl⟩
  intro k φ x y h
  have a := (robinson_agreement ec φ.ex A B m n f x).mp
    (BoundedFormula.realize_ex.mpr ⟨y,h⟩)
  obtain ⟨z,t⟩ := BoundedFormula.realize_ex.mp a
  have b := (robinson_agreement ec φ A B m n f (Fin.snoc x z)).mpr t
  rw [Fin.comp_snoc] at b
  exact ⟨z,b⟩

end Dissertation.Phase2.Witness
