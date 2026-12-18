import SurrealAnalysis.Trees.P2SignFull
import Mathlib.ModelTheory.Semantics

/-! The language at the end of the Background tree definition.
The root and ancestor assertions are individual first-order sentences.
No scheme defining well-foundedness in that language is presumed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open FirstOrder FirstOrder.Language
open Dissertation.B060 (length)
open Dissertation.SurdReview (Prior)

inductive Func : ℕ → Type
  | zero : Func 0

inductive Rel : ℕ → Type
  | less : Rel 2
  | simpler : Rel 2

def baseLanguage : Language := ⟨Func,Rel⟩

/-- Pull back the two relations along a given realization of the domain. -/
def interpretation {X : Type*} (v : X → Surreal.{u}) (z : X) : baseLanguage.Structure X where
  funMap := fun _ _ => z
  RelMap := fun {n} (r : Rel n) (a : Fin n → X) =>
    match r with
    | .less => v (a 0) < v (a 1)
    | .simpler => Prior (v (a 0)) (v (a 1))

instance baseStructure : baseLanguage.Structure Surreal.{u} := interpretation id 0

abbrev Stage (T : Ordinal.{u}) := {x : Surreal.{u} // length x < T}

instance stageStructure (T : Ordinal.{u}) [h : Fact (0 < T)] :
    baseLanguage.Structure (Stage T) :=
  interpretation Subtype.val ⟨0,by simpa using h.out⟩

/-- In this signature every inclusion at positive heights is an embedding.
This does not assert elementarity. -/
def stageEmbedding {T U : Ordinal.{u}} [Fact (0 < T)] [Fact (0 < U)] (h : T ≤ U) :
    Stage T ↪[baseLanguage] Stage U where
  toFun x := ⟨x.val,x.property.trans_le h⟩
  inj' := fun _ _ e => Subtype.ext (congrArg (fun y : Stage U => y.val) e)
  map_fun' := by intro n r a; rfl
  map_rel' := by intro n r a; cases r <;> rfl

def simpler {α : Type} (x y : baseLanguage.Term α) :=
  (show baseLanguage.Relations 2 from Rel.simpler).formula₂ x y

def less {α : Type} (x y : baseLanguage.Term α) :=
  (show baseLanguage.Relations 2 from Rel.less).formula₂ x y

def rootSentence : baseLanguage.Sentence :=
  let z : baseLanguage.Term Unit := func Func.zero Fin.elim0
  let x : baseLanguage.Term Unit := var ()
  Formula.iAlls Sum.inr ((z.equal x) ⊔ simpler z x)

theorem root_true : Surreal.{u} ⊨ rootSentence := by
  unfold Sentence.Realize
  simp only [rootSentence, simpler, Formula.realize_iAlls, Formula.realize_sup,
    Formula.realize_equal, Formula.realize_rel₂]
  intro f
  change (0 : Surreal.{u}) = f () ∨ Prior 0 (f ())
  exact (eq_or_ne 0 (f ())).imp_right (fun h => ⟨zero_prefix _,h⟩)

def lexSentence : baseLanguage.Sentence :=
  let a : baseLanguage.Term Bool := var false
  let b : baseLanguage.Term Bool := var true
  let x : baseLanguage.Term (Bool ⊕ Unit) := var (.inl false)
  let y : baseLanguage.Term (Bool ⊕ Unit) := var (.inl true)
  let z : baseLanguage.Term (Bool ⊕ Unit) := var (.inr ())
  let inc := (a.equal b).not ⊓ ((simpler a b).not ⊓ (simpler b a).not)
  let anc := simpler z x ⊓ (simpler z y ⊓
    ((less x z ⊓ less z y) ⊔ (less y z ⊓ less z x)))
  Formula.iAlls Sum.inr (inc.iff (Formula.iExs id anc))

theorem lex_true : Surreal.{u} ⊨ lexSentence := by
  unfold Sentence.Realize
  simp only [lexSentence, simpler, less, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_iExs, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, Formula.realize_rel₂]
  intro f
  change signTree.Incomparable (f false) (f true) ↔
    ∃ g : Unit → Surreal.{u}, Prior (g ()) (f false) ∧ Prior (g ()) (f true) ∧
      (f false < g () ∧ g () < f true ∨ f true < g () ∧ g () < f false)
  rw [lexicographic]
  exact ⟨fun ⟨z,h⟩ => ⟨fun _ => z,h⟩,fun ⟨g,h⟩ => ⟨g (),h⟩⟩

end Dissertation.Phase2.Signs
