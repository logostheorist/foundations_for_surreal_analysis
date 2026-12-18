import SurrealAnalysis.Marker.P2Marker
import SurrealAnalysis.Theories.P2WitnessDiagram

/-! Complete types over a parameter list are joint types whose restriction
to the old variables is the type of that list. No simultaneous choice of
realizations is part of the saturation predicate. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Marker
open FirstOrder FirstOrder.Language Cardinal Order
variable {L : Language.{u,u}} {M N I : Type u} [L.Structure M] [L.Structure N]
  {κ : Cardinal.{u}} {n : ℕ}

def Over (L : Language.{u,u}) {M : Type u} [L.Structure M]
    (b : I → M) (p : (L.completeTheory M).CompleteType (I ⊕ Fin n)) :=
  ∀ {k} (φ : L.Formula (Fin k)) (i : Fin k → I),
    Formula.equivSentence (φ.relabel (Sum.inl ∘ i)) ∈ p ↔ φ.Realize (b ∘ i)

theorem over_iff [Nonempty N] [N ⊨ L.completeTheory M] (b : I → M) (z : I ⊕ Fin n → N) :
    Over L b ((L.completeTheory M).typeOf z) ↔ Same L (z ∘ Sum.inl) b := by
  simp only [Over,Same,Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel,
    Function.comp_assoc]
  exact ⟨fun h _ φ i => (h φ i).symm,fun h _ φ i => (h φ i).symm⟩

theorem same_type [Nonempty M] [Nonempty N] [Nonempty I]
    [N ⊨ L.completeTheory M] (a : I → N) (b : I → M) :
    Same L a b ↔ (L.completeTheory M).typeOf b = (L.completeTheory M).typeOf a := by
  constructor
  · intro h
    apply SetLike.ext
    intro σ
    rw [Theory.CompleteType.mem_typeOf,Theory.CompleteType.mem_typeOf]
    let φ := Formula.equivSentence.symm σ
    obtain ⟨k,f,g,s⟩ := Witness.code_vars φ
    have t := h (φ.relabel f) g
    rw [Formula.realize_relabel,Formula.realize_relabel] at t
    exact (Witness.agree_on_vars φ b _ (fun i p => congrArg b (s i p).symm)).trans
      (t.trans (Witness.agree_on_vars φ _ a (fun i p => congrArg a (s i p))))
  · intro h k φ i
    have t := SetLike.ext_iff.mp h (Formula.equivSentence (φ.relabel i))
    simpa only [Theory.CompleteType.formula_mem_typeOf,Formula.realize_relabel] using t

def Realizes (L : Language.{u,u}) (M : Type u) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{u}) :=
  ∀ (I : Type u), #I < κ → ∀ (b : I → M) (n : ℕ), 0 < n →
    ∀ p : (L.completeTheory M).CompleteType (I ⊕ Fin n), Over L b p →
      ∃ y : Fin n → M, (L.completeTheory M).typeOf (Sum.elim b y) = p

theorem types [Nonempty M] : Saturated L M κ ↔ Realizes L M κ := by
  constructor
  · intro h I k b n pos p r
    haveI : Nonempty (I ⊕ Fin n) := ⟨.inr ⟨0,pos⟩⟩
    obtain ⟨A,z,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
    obtain ⟨y,q⟩ := h A inferInstance k _ _ ((over_iff b z).mp r) n (z ∘ Sum.inr)
    have e : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      funext i
      cases i <;> rfl
    rw [e] at q
    exact ⟨_,(same_type _ _).mp q⟩
  · intro h N _ _ _ I k a b r n x
    cases n with
    | zero =>
      let f : I ⊕ Fin 0 → I := Sum.elim id Fin.elim0
      refine ⟨Fin.elim0,?_⟩
      convert r.reindex f using 1 <;> funext i <;> cases i with
      | inl => rfl
      | inr i => exact Fin.elim0 i
    | succ n =>
      obtain ⟨y,e⟩ := h I k b _ (Nat.succ_pos n) _ ((over_iff b (Sum.elim a x)).mpr r)
      exact ⟨y,(same_type _ _).mpr e⟩

end Dissertation.Phase2.Marker
