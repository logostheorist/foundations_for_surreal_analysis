import SurrealAnalysis.Theories.P2WitnessNames

/-! §6.8. Diagrams over a constant for every parameter, in Mathlib's
language with constants. Use the equivalence with parameter formulas
to record the atomic fragment. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
variable {L : Language.{u,v}} {A B : Type*} [L.Structure A] [L.Structure B]

def positiveDiagram (L : Language.{u,v}) (A : Type*) [L.Structure A] : L[[A]].Theory :=
  {σ | (Formula.equivSentence.symm σ).IsAtomic ∧ σ ∈ L.elementaryDiagram A}

def atomicDiagram (L : Language.{u,v}) (A : Type*) [L.Structure A] : L[[A]].Theory :=
  positiveDiagram L A ∪
  {σ | ∃ φ : L.Formula A, φ.IsAtomic ∧ ¬φ.Realize id ∧ σ = Formula.equivSentence φ.not}

def realizes (p : A → B) (D : L[[A]].Theory) := ∀ σ ∈ D, names p σ

theorem positive_iff (φ : L.Formula A) :
    Formula.equivSentence φ ∈ positiveDiagram L A ↔ φ.IsAtomic ∧ φ.Realize id := by
  simp only [positiveDiagram,Set.mem_setOf_eq,_root_.Equiv.symm_apply_apply,named_iff]

def row {n : ℕ} (f : L.Functions n) (x : Fin n → A) (y : A) : L.Formula A :=
  Term.equal (.func f fun i => .var (x i)) (.var y)

omit [L.Structure A] in
theorem row_atomic {n : ℕ} (f : L.Functions n) (x : Fin n → A) (y : A) :
    (row f x y).IsAtomic := .equal _ _

theorem row_iff {n : ℕ} (f : L.Functions n) (x : Fin n → A) (y : A) :
    Formula.equivSentence (row f x y) ∈ positiveDiagram L A ↔ funMap f x = y := by
  rw [positive_iff,and_iff_right (row_atomic _ _ _),row,Formula.realize_equal]
  rfl

theorem row_negative {n : ℕ} (f : L.Functions n) (x : Fin n → A) (y : A)
    (h : funMap f x ≠ y) :
    Formula.equivSentence (row f x y).not ∈ atomicDiagram L A :=
  .inr ⟨_,row_atomic _ _ _,fun k => h (Formula.realize_equal.mp k),rfl⟩

theorem realizes_positive (p : A → B) :
    realizes p (positiveDiagram L A) ↔
      ∀ φ : L.Formula A, φ.IsAtomic → φ.Realize id → φ.Realize p := by
  constructor
  · intro h φ q t
    exact (names_iff _ _).mp (h _ ((positive_iff _).mpr ⟨q,t⟩))
  intro h σ
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [positive_iff,names_iff]
  exact fun t => h _ t.1 t.2

theorem realizes_atomic (p : A → B) :
    realizes p (atomicDiagram L A) ↔
      ∀ φ : L.Formula A, φ.IsAtomic → (φ.Realize p ↔ φ.Realize id) := by
  constructor
  · intro h φ q
    refine ⟨?_,fun t => (names_iff _ _).mp (h _ (.inl ((positive_iff _).mpr ⟨q,t⟩)))⟩
    intro t
    by_contra k
    exact (Formula.realize_not.mp ((names_iff _ _).mp
      (h _ (.inr ⟨_,q,k,rfl⟩)))) t
  rintro h σ (a|⟨φ,q,k,rfl⟩)
  · exact (realizes_positive p).mpr (fun _ q => (h _ q).mpr) σ a
  exact (names_iff _ _).mpr (Formula.realize_not.mpr (mt (h _ q).mp k))

theorem diagram_hom (p : A → B) :
    realizes p (positiveDiagram L A) ↔ ∃ f : A →[L] B, ∀ x, f x = p x := by
  rw [realizes_positive]
  constructor
  · intro h
    refine ⟨⟨p,?_,?_⟩,fun _ => rfl⟩
    · intro n f x
      exact (Formula.realize_equal.mp (h _ (row_atomic f x (funMap f x))
        (Formula.realize_equal.mpr rfl))).symm
    intro n r x k
    exact Formula.realize_rel.mp (h (r.formula (Term.var ∘ x)) (.rel _ _)
      (Formula.realize_rel.mpr k))
  rintro ⟨f,e⟩ φ q h
  rw [← funext e]
  cases q with
  | equal t s =>
    simp only [Formula.Realize,BoundedFormula.realize_bdEqual] at h ⊢
    rw [show Sum.elim (f : A → B) (default : Fin 0 → B) = f ∘ Sum.elim id default by
      funext i; cases i with
      | inl a => rfl
      | inr b => exact Fin.elim0 b]
    rw [HomClass.realize_term,HomClass.realize_term,h]
  | rel r t =>
    simp only [Formula.Realize,BoundedFormula.realize_rel] at h ⊢
    rw [show Sum.elim (f : A → B) (default : Fin 0 → B) = f ∘ Sum.elim id default by
      funext i; cases i with
      | inl a => rfl
      | inr b => exact Fin.elim0 b]
    simp only [HomClass.realize_term]
    exact f.map_rel _ _ h

theorem diagram_embedding (p : A → B) :
    realizes p (atomicDiagram L A) ↔ ∃ f : A ↪[L] B, ∀ x, f x = p x := by
  rw [realizes_atomic]
  constructor
  · intro h
    obtain ⟨f,e⟩ := (diagram_hom p).mp ((realizes_positive p).mpr
      (fun _ k => (h _ k).mpr))
    rw [← funext e] at h
    refine ⟨⟨⟨f,?_⟩,fun g => f.map_fun g,?_⟩,e⟩
    · intro x y t
      exact Formula.realize_equal.mp ((h (Term.equal (.var x) (.var y)) (.equal _ _)).mp
        (Formula.realize_equal.mpr t))
    intro n r x
    have a := h (r.formula (Term.var ∘ x)) (.rel _ _)
    rwa [Formula.realize_rel,Formula.realize_rel] at a
  rintro ⟨f,e⟩ φ q
  have h := atomic_agreement f q id default
  rwa [Function.comp_id,funext e,Unique.eq_default (p ∘ (default : Fin 0 → A))] at h

theorem decides (p : A → B) (h : realizes p (atomicDiagram L A))
    {φ : L.Formula A} (q : φ.IsQF) :
    names p (Formula.equivSentence φ) ↔ Formula.equivSentence φ ∈ L.elementaryDiagram A := by
  rw [names_iff,named_iff]
  obtain ⟨f,e⟩ := (diagram_embedding p).mp h
  have t := qf_agreement f q id default
  rwa [Function.comp_id,funext e,Unique.eq_default (p ∘ (default : Fin 0 → A))] at t

theorem diagram_elementary (p : A → B) :
    realizes p (L.elementaryDiagram A) ↔ ∃ f : A ↪ₑ[L] B, ∀ x, f x = p x := by
  constructor
  · intro h
    have transfer (φ : L.Formula A) (t : φ.Realize id) :=
      (names_iff _ _).mp (h _ ((named_iff _).mpr t))
    refine ⟨⟨p,?_⟩,fun _ => rfl⟩
    intro n φ x
    have l : (φ.relabel x).Realize p ↔ (φ.relabel x).Realize id := by
      refine ⟨?_,transfer _⟩
      intro u
      by_contra k
      exact Formula.realize_not.mp (transfer _ (Formula.realize_not.mpr k)) u
    rwa [Formula.realize_relabel,Formula.realize_relabel,Function.id_comp] at l
  rintro ⟨f,e⟩ σ
  obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [named_iff,names_iff,← funext e,← Function.comp_id (f := (f : A → B))]
  exact (f.map_formula _ id).mpr

end Dissertation.Phase2.Witness
