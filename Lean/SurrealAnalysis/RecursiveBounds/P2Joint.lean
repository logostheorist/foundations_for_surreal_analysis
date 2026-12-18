import SurrealAnalysis.Uniformity.P2CompoundUniform
import SurrealAnalysis.RecursiveBounds.Options

/-! Addendum 11. At a tuple, every component can read every earlier
component. Undefined evaluations and unseparated cuts are allowed off
the recursively reached histories. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Joint
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025 Eval

variable {n : ℕ} {I : Type u}
abbrev Table (n : ℕ) (I : Type u) := Inputs.{u} n → I → Surreal.{u}
abbrev History (x : Inputs.{u} n) (I : Type u) := ∀ y, Shorter y x → I → Surreal.{u}
abbrev Program (n : ℕ) (I : Type u) :=
  ∀ x : Inputs.{u} n, History x I → I → Option (Rule.{u} n)

variable (P : Program n I)

def prior (F : Table n I) (x : Inputs n) : History x I := fun y _ => F y

def solves (x : Inputs n) (h : History x I) (i : I) (z : Surreal) :=
  ∃ T, P x h i = some T ∧ Presents (output T (canonical_input x)) z

def step (x : Inputs n) (h : History x I) (i : I) : Surreal := by
  classical
  exact if e : ∃ z, solves P x h i z then e.choose else 0

def evaluate : Table n I := (tuple_wf n).fix (C := fun _ => I → Surreal) (step P)

theorem equation (x : Inputs n) :
    evaluate P x = step P x (prior (evaluate P) x) := by
  unfold evaluate
  rw [WellFounded.fix_eq]
  rfl

def admissible := ∀ x i, ∃ T, P x (prior (evaluate P) x) i = some T ∧
  Separated (output T (canonical_input x))

def solution (F : Table n I) := ∀ x i, solves P x (prior F x) i (F x i)

theorem canonical (ok : admissible P) : solution P (evaluate P) := by
  intro x i
  obtain ⟨T,e,s⟩ := ok x i
  obtain ⟨z,p,_⟩ := output_exists T (canonical_input x) s
  have ex : ∃ y, solves P x (prior (evaluate P) x) i y := ⟨z,T,e,p⟩
  rw [congrFun (equation P x) i,step,dif_pos ex]
  exact ex.choose_spec

theorem unique (ok : admissible P) : ∃! F, solution P F := by
  refine ⟨evaluate P,canonical P ok,fun F hf => ?_⟩
  funext x
  induction x using (tuple_wf n).induction with
  | h x ih =>
    have he : prior F x = prior (evaluate P) x := funext fun y => funext fun l => ih y l
    funext i
    obtain ⟨T,e,s⟩ := ok x i
    have q := output_exists T (canonical_input x) s
    obtain ⟨U,u,p⟩ := hf x i
    obtain ⟨V,v,r⟩ := canonical P ok x i
    rw [he,e] at u
    rw [e] at v
    cases Option.some.inj u
    cases Option.some.inj v
    exact q.unique p r

theorem arbitrary (R : I → Rule.{u} n)
    (h : ∀ i, Tests (R i) (fun x => evaluate P x i)) (i : I) :
    Uniform (R i) (fun x => evaluate P x i) := equiv_uniformity.mpr (h i)

end Dissertation.Phase2.Compounds.Joint
