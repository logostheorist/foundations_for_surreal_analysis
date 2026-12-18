import SurrealAnalysis.Theories.P2WitnessDiagram

/-! §§6.8–9. The universal fragment suffices for joint embedding.
Existential closure on the left gives a strong amalgam with an
elementary embedding on the right. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language ClusterH
variable {L : Language.{u,u}} {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C]

def universal (L : Language.{u,u}) (A : Type u) [L.Structure A] : L.Theory :=
  {σ | (∃ q : Matrix L, q.outputs = 0 ∧ q.formula.IsQF ∧ σ = sentence q) ∧ A ⊨ σ}

theorem universal_sub (L : Language.{u,u}) (A : Type u) [L.Structure A] :
    universal L A ⊆ trueFragment L A := by
  rintro _ ⟨⟨m,_,p,e⟩,a⟩
  exact ⟨⟨m,p,e⟩,a⟩

theorem universal_diagram [Nonempty B] (h : B ⊨ universal L A)
    (s : Finset (Test L B)) : ∃ p : B → A, ∀ t ∈ s, Holds p t := by
  classical
  obtain ⟨n,ix,read,onVars⟩ := code_vars (diagram s)
  let slots : B → Fin n ⊕ Fin 0 := Sum.inl ∘ ix
  let m : Matrix L := ⟨n,0,((diagram s).relabel slots).not⟩
  by_contra fail
  have r : A ⊨ sentence m := by
    apply (sentence_iff _).mpr
    intro x
    refine ⟨(default : Fin 0 → A),?_⟩
    unfold m Sat
    dsimp only
    rw [Formula.realize_not,Formula.realize_relabel]
    exact fun q => fail ⟨_,(diagram_iff _ _).mp q⟩
  obtain ⟨y,hy⟩ := (sentence_iff _).mp ((Theory.model_iff _).mp h (sentence m)
    ⟨⟨m,rfl,((diagram_qf s).relabel _).not,rfl⟩,r⟩) read
  unfold m Sat at hy
  dsimp only at hy
  rw [Formula.realize_not,Formula.realize_relabel] at hy
  apply hy
  apply (agree_on_vars _ _ id ?_).mpr (diagram_self s)
  exact fun b hb => onVars b hb

theorem jointly [Nonempty A] {I : Type u} (D : I → Type u)
    [∀ i, L.Structure (D i)] [∀ i, Nonempty (D i)] (h : ∀ i, D i ⊨ universal L A) :
    ∃ (M : Type u) (_s : L.Structure M), Nonempty M ∧ M ⊨ L.completeTheory A ∧
      Nonempty (∀ i, D i ↪[L] M) := by
  obtain ⟨⟨e⟩,k⟩ := joint L A D fun i => universal_diagram (h i)
  exact ⟨_,_,⟨e (Classical.arbitrary _)⟩,(Theory.model_iff _).mpr
    (fun σ p => (e.map_sentence _).mp (mem_completeTheory.mp p)),k⟩

theorem jointly_ae [Nonempty A] {I : Type u} (D : I → Type u)
    [∀ i, L.Structure (D i)] [∀ i, Nonempty (D i)] (h : ∀ i, D i ⊨ trueFragment L A) :
    ∃ (M : Type u) (_s : L.Structure M), Nonempty M ∧ M ⊨ L.completeTheory A ∧
      Nonempty (∀ i, D i ↪[L] M) :=
  jointly D (fun i => (Theory.model_iff _).mpr
    (fun σ t => (Theory.model_iff _).mp (h i) σ (universal_sub _ _ t)))

theorem elementary_ec {f : A ↪[L] B} (h : Elementary f) :
    ExistentiallyClosed f := by
  obtain ⟨g,p⟩ := h
  intro q _ x
  have e := g.map_formula (q.formula.iExs id) x
  rw [funext p,Formula.realize_iExs,Formula.realize_iExs] at e
  exact e.mp

theorem strong_amalgam [Nonempty A] [Nonempty B] [Nonempty C]
    {f : A ↪[L] B} (g : A ↪[L] C) (ec : ExistentiallyClosed f)
    {S : L.Theory} (m : C ⊨ S) :
    ∃ (M : Type u) (_s : L.Structure M), Nonempty M ∧ M ⊨ S ∧
      ∃ (e : B ↪[L] M) (k : C ↪ₑ[L] M), (∀ a, e (f a) = k (g a)) ∧
        ∀ b c, e b = k c → ∃ a, f a = b ∧ g a = c := by
  obtain ⟨e,k,h,l⟩ := strong f g (finite_retraction ec)
  exact ⟨_,_,⟨k (Classical.arbitrary _)⟩,(Theory.model_iff _).mpr
    (fun σ p => (k.map_sentence _).mp ((Theory.model_iff _).mp m σ p)),e,k,h,l⟩

end Dissertation.Phase2.Witness
