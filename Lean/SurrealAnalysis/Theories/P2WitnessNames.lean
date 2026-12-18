import SurrealAnalysis.Transfer.P2WitnessCounterexample

/-! Actual sentences over the expansion with a constant per element.
The smaller model uses its self expansion. In the larger one the
interpretation of the new names is given by the embedding. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]

def names (f : A → B) (σ : L[[A]].Sentence) : Prop :=
  @Sentence.Realize _ B (@Language.withConstantsStructure L B _ A (constantsOn.structure f)) σ

omit [L.Structure A] in
theorem names_iff (f : A → B) (φ : L.Formula A) :
    names f (Formula.equivSentence φ) ↔ φ.Realize f := by
  have h := Formula.realize_equivSentence_symm B (Formula.equivSentence φ) f
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

theorem named_iff (φ : L.Formula A) :
    Formula.equivSentence φ ∈ L.elementaryDiagram A ↔ φ.Realize id := by
  rw [mem_completeTheory,Formula.realize_equivSentence]
  rfl

def entry (g : L.Functions 1) (x y : A) : L.Formula A :=
  Term.equal (.func g fun _ => .var x) (.var y)

omit [L.Structure A] in
theorem entry_is_atomic (g : L.Functions 1) (x y : A) :
    (entry g x y).IsAtomic := BoundedFormula.IsAtomic.equal _ _

theorem table (g : L.Functions 1) (x y : A) :
    Formula.equivSentence (entry g x y) ∈ L.elementaryDiagram A ↔ app g x = y := by
  rw [named_iff]
  simp [entry,app,Term.realize]

theorem table_agreement (f : A ↪[L] B) (g : L.Functions 1) (x y : A) :
    names f (Formula.equivSentence (entry g x y)) ↔
      Formula.equivSentence (entry g x y) ∈ L.elementaryDiagram A := by
  rw [names_iff,table,← rows_agree f]
  simp [entry,app,Term.realize]

def missingName (g : L.Functions 1) (x : A) : L[[A]].Sentence :=
  Formula.equivSentence ((missingColumn g).relabel (fun _ => x))

theorem missing_name (f : A ↪[L] B) (g : L.Functions 1) (x : A) :
    missingName g x ∈ L.elementaryDiagram A ∧ ¬names f (missingName g x) ↔
      (¬∃ y, app g y = x) ∧ ∃ y, app g y = f x := by
  rw [missingName,named_iff,names_iff,Formula.realize_relabel,Formula.realize_relabel]
  simp only [Function.comp_def,id_eq,missing_iff,not_not]

theorem delayed_column {γ δ : Ordinal.{u}} (h : γ < δ) :
    let g := Delay.d (Dissertation.B060.eps γ)
    let e := Delay.inclusion (Dissertation.B060.eps γ) h.le
    missingName g (Delay.treeOne γ) ∈ (Delay.lang (Dissertation.B060.eps γ)).elementaryDiagram
      (Tree (Dissertation.B060.eps γ)) ∧
    ¬names e (missingName g (Delay.treeOne γ)) := by
  apply (missing_name _ _ _).mpr
  refine ⟨?_,Delay.boundary h,Subtype.ext (Delay.at_boundary _)⟩
  rintro ⟨x,k⟩
  exact zero_ne_one ((Delay.off (Delay.eps_limit γ) x.property).symm.trans
    (congrArg Subtype.val k))

end Dissertation.Phase2.Witness
