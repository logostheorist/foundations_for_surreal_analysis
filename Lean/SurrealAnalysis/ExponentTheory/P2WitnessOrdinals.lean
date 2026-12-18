import SurrealAnalysis.Theories.P2WitnessGround
import SurrealAnalysis.ExponentTheory.GroundDiagram
import SurrealAnalysis.ExponentTheory.ExponentGuard

/-! The actual proposed theory. Closed terms for ordinal caps use
the B085 Cantor recursion. Item (16) refers to the complete ground
atomic diagram of a first-tree expansion with its given exponential.
The truth of the remaining axioms is not assumed in that expansion. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language Dissertation.B060 Dissertation.SurdReview Hull
open Dissertation.Phase2.Cuesta
open Dissertation.GroundDiagram (Closed)

abbrev Initial := ↥(epsField (0 : Ordinal.{u}))
local notation "ι" => Ordinal.toSurreal

def translateClosed : Closed → T Empty
  | .zero => zero
  | .one => one
  | .plus l r => plus (translateClosed l) (translateClosed r)
  | .neg l => neg (translateClosed l)
  | .times l r => times (translateClosed l) (translateClosed r)
  | .exp l => exp (translateClosed l)
  | .omega l => om (translateClosed l)

def fullOps (E : Surreal.{u} → Surreal.{u}) : Ops Surreal.{u} := ⟨E,omegaMap⟩

theorem translated (E : Surreal.{u} → Surreal.{u}) (t : Closed) :
    letI := fullOps E
    value Surreal.{u} (translateClosed t) =
      Dissertation.GroundDiagram.eval (Dissertation.GroundDiagram.ambient E) t := by
  letI := fullOps E
  unfold value
  induction t <;> simp_all only [translateClosed,run_zero,run_one,run_plus,run_neg,
    run_times,run_exp,run_om,Dissertation.GroundDiagram.eval,Dissertation.GroundDiagram.ambient]
  all_goals rfl

def numeral (a : Ordinal.{u}) (h : a < eps 0) : T Empty :=
  translateClosed (Dissertation.GroundDiagram.names h).choose

theorem numeral_value (E : Surreal.{u} → Surreal.{u}) {a : Ordinal.{u}} (h : a < eps 0) :
    letI := fullOps E
    value Surreal.{u} (numeral a h) = ι a := by
  letI := fullOps E
  exact (translated E _).trans ((Dissertation.GroundDiagram.names h).choose_spec E)

def caps : Set (T Empty) := {t | ∃ (a : Ordinal.{u}) (h : a < eps 0), t = numeral a h}

def baseTable (E : Initial.{u} → Initial.{u}) : L.Theory :=
  letI := fieldOps E
  L.completeTheory Initial.{u}

def proposed (E : Initial.{u} → Initial.{u}) : L.Theory := T₀ (baseTable E) caps.{u}

theorem proposed_ae (E : Initial.{u} → Initial.{u}) : ∀ σ ∈ proposed E, IsAE σ := theory_ae

variable {E g : Surreal.{u} → Surreal.{u}}

def restrictExp (h : ∀ x : Initial.{u}, length (E x.val) < eps 0) : Initial.{u} → Initial.{u} :=
  fun x => ⟨_,h x⟩

def includeBase (h : ∀ x : Initial.{u}, length (E x.val) < eps 0) :
    letI := fullOps E
    letI := fieldOps (restrictExp h)
    Initial.{u} ↪[L] Surreal.{u} :=
  letI := fullOps E
  letI := fieldOps (restrictExp h)
  { toFun := Subtype.val
    inj' := Subtype.val_injective
    map_fun' := by
      intro n f a
      change FunctionSymbol n at f
      cases f <;> rfl
    map_rel' := by
      intro n r a
      change RelationSymbol n at r
      cases r
      rfl }

theorem all_terms (h : ∀ x : Initial.{u}, length (E x.val) < eps 0) (t : T Empty) :
    letI := fullOps E
    letI := fieldOps (restrictExp h)
    (value Initial.{u} t).val = value Surreal.{u} t := by
  letI := fullOps E
  letI := fieldOps (restrictExp h)
  have e := term_agreement (includeBase h) t default
  rw [Unique.eq_default ((includeBase h) ∘ (default : Empty → Initial.{u}))] at e
  exact e.symm

theorem literals (h : ∀ x : Initial.{u}, length (E x.val) < eps 0)
    {σ : L.Sentence} (l : GroundLiteral σ) :
    letI := fullOps E
    σ ∈ baseTable (restrictExp h) ↔ Surreal.{u} ⊨ σ := by
  letI := fullOps E
  letI := fieldOps (restrictExp h)
  have q : σ.IsQF := by
    rcases l with a|⟨_,a,rfl⟩
    · exact a.isQF
    exact a.isQF.not
  have e := qf_agreement (includeBase h) q default default
  rw [Unique.eq_default ((includeBase h) ∘ (default : Empty → Initial.{u})),
      Unique.eq_default ((includeBase h) ∘ (default : Fin 0 → Initial.{u}))] at e
  exact mem_completeTheory.trans e.symm

theorem signed (h : ∀ x : Initial.{u}, length (E x.val) < eps 0) {a : Ordinal.{u}} (ha : a < eps 0) :
    letI := fieldOps (restrictExp h)
    (value Initial.{u} (numeral a ha)).val = ι a ∧ (value Initial.{u} (neg (numeral a ha))).val = -ι a := by
  letI := fullOps E
  letI := fieldOps (restrictExp h)
  have p := (all_terms h _).trans (numeral_value E ha)
  exact ⟨p,congrArg Neg.neg p⟩

theorem guard_sentence (fixed : ∀ x : Surreal.{u}, 0 < x → x < 1 →
    (∀ n : ℕ, 0 < n → (n : Surreal) * omegaMap (-1) < x) → g x = x)
    (rel : Dissertation.ExpDiagram.Relation E g) (B : Initial.{u} → Initial.{u}) :
    letI := fullOps E
    Surreal.{u} ⊨ sentence (block (table := baseTable B) (caps := caps.{u}) .guarded) := by
  letI := fullOps E
  apply (sentence_iff _).mpr
  intro v
  refine ⟨fun _ => 0,?_⟩
  simp only [Sat,block,StepGuard,Fix,Formula.realize_imp,Formula.realize_inf,run_lt,run_zero,
    run_one,run_neg,run_om,run_exp,run_eq,x,Term.realize_var,Sum.elim_inl]
  intro h
  exact Dissertation.ExponentGuard.guarded_identity fixed rel _ _
    ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩

theorem capped_sentence (m : StrictMono E) (rel : Dissertation.ExpDiagram.Relation E g)
    (o : Dissertation.GuardComparison.OrdinalCuts g) (p : Dissertation.GroundDiagram.PositiveCuts g)
    {t : T Empty} (h : t ∈ caps.{u}) (B : Initial.{u} → Initial.{u}) :
    letI := fullOps E
    Surreal.{u} ⊨ sentence (block (table := baseTable B) (.capped t h)) := by
  letI := fullOps E
  obtain ⟨a,l,rfl⟩ := h
  apply (sentence_iff _).mpr
  intro v
  refine ⟨fun _ => 0,?_⟩
  simp only [Sat,block,Fix,Formula.realize_imp,Formula.realize_inf,Formula.realize_not,
    run_lt,run_one,run_om,run_exp,run_eq,x,Term.realize_var,Term.realize_relabel,Sum.elim_inl]
  intro k
  have e := k.2
  rw [Unique.eq_default (α := Empty → Surreal.{u}) (_ ∘ Empty.elim),
    ← value,numeral_value E] at e
  exact (Dissertation.GroundDiagram.capped_interval m rel o p l
    (le_of_not_gt k.1) (le_of_not_gt e)).2

end Dissertation.Phase2.Witness.Omega
