import SurrealAnalysis.Compounds.P2CompoundSum
import SurrealAnalysis.Compounds.P2CompoundExactGrid
import SurrealAnalysis.Uniformity.P2Uniform
import SurrealAnalysis.Compounds.P2CompoundPlay

/-! §3.1. The basic number rules in the exact slot grammar. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.Phase2.Arithmetic
open scoped Dissertation.Phase2.Cuesta

theorem generated_zero : Generated (fun _ : Inputs.{u} 1 => (0 : Surreal.{u})) := by
  refine .adj (ar := oneArity) (G := ids) ⟨emptyFamily _,emptyFamily _⟩
    (fun _ => .coord (0 : Fin 1))
    ⟨by decide,⟨fun i => PEmpty.elim i,fun i => PEmpty.elim i⟩,Eval.equiv_uniformity.mp ?_⟩
  intro x C p
  unfold Eval.output Rule.eval
  dsimp only
  rw [empty_values]
  exact zero_rule

variable {n : ℕ} {x : Inputs.{u} n} {C : Fin n → Sides.{u}}

def projectionTerm (i : Fin n) (b : Bool) (_ : ULift.{u} Unit) : Pol.{u} n :=
  line (token (i,b)) (fun _ => .lit 0)

theorem projection_options (i : Fin n) (b : Bool) (h : Eval.SetInput C x) (f : Op n) :
    Eval.values ((options (projectionTerm i b)).terms ids f) h = side (C i) b := by
  ext y
  rw [option_iff]
  have e (j : ULift.{u} Unit) : Values h f (projectionTerm i b j) y ↔ y ∈ side (C i) b := by
    have s : (plain (projectionTerm.{u} i b j)).slots = {(i,b)} := by
      ext k
      rw [projectionTerm,line_slots,token_slots]
      simp [Polynomial.slots]
    rw [slot_iff (j := (i,b)) (h := id) s,Set.image_id]
    intro v
    rw [projectionTerm,line_value]
    simp [Polynomial.value,token,Generator.value,ids]
  exact ⟨fun ⟨j,t⟩ => (e j).mp t,fun t => ⟨⟨()⟩,(e _).mpr t⟩⟩

theorem generated_projection (i : Fin n) : Generated (fun x : Inputs.{u} n => x i) := by
  apply generated_plain (l := projectionTerm i false) (r := projectionTerm i true) (Fin.pos i)
  intro x C h
  unfold Eval.output Rule.eval
  dsimp only
  rw [projection_options,projection_options]
  exact h.1 i

def succTerm (b : Bool) : Pol.{u} 1 := callTerm (changeOne 0 b)
def successor : Op.{u} 1 := fun x => x 0 + 1

theorem succ_iff {x : Inputs.{u} 1} {C : Fin 1 → Sides} (h : Eval.SetInput C x)
    (b : Bool) (y : Surreal.{u}) :
    Values h successor (succTerm b) y ↔ y ∈ (· + 1) '' side (C 0) b := by
  apply slot_iff (j := (0,b)) (h := (· + 1)) (call_slots 0 b)
  intro v
  simp [call_value,successor]

def succLeft : ULift.{u} Bool → Pol.{u} 1
  | ⟨false⟩ => variableTerm true
  | ⟨true⟩ => succTerm false

def succRight (_ : ULift.{u} Unit) := succTerm.{u} true

theorem current_iff {x : Inputs.{u} 1} {C : Fin 1 → Sides} (h : Eval.SetInput C x)
    (y : Surreal.{u}) : Values h successor (variableTerm true) y ↔ y = x 0 := by
  have e (v : Supply.{u} 1) : (plain (variableTerm true)).value ids successor x v = x 0 :=
    (plain_value _ _ _ _).trans variable_value
  constructor
  · rintro ⟨v,_,rfl⟩
    exact e v
  · rintro rfl
    exact ⟨fun _ => 0,by
      simp [Allowed,plain,Fraction.slots,variableTerm,Polynomial.slots,Affine.slots],e _⟩

theorem succ_options {x : Inputs.{u} 1} {C : Fin 1 → Sides} (h : Eval.SetInput C x) :
    Eval.output ((Rule.mk (options succLeft) (options succRight)).eval ids successor) h =
      successorStep (· + 1) (C 0) (x 0) := by
  unfold Eval.output Rule.eval successorStep
  dsimp only
  congr 1
  · ext y
    rw [option_iff]
    constructor
    · rintro ⟨⟨_|_⟩,p⟩
      · exact .inl ((current_iff h _).mp p)
      · exact .inr ((succ_iff h false _).mp p)
    · rintro (p|p)
      · exact ⟨⟨false⟩,(current_iff h _).mpr p⟩
      · exact ⟨⟨true⟩,(succ_iff h false _).mpr p⟩
  · ext y
    rw [option_iff]
    exact ⟨fun ⟨_,p⟩ => (succ_iff h true _).mp p,fun p => ⟨⟨()⟩,(succ_iff h true _).mpr p⟩⟩

theorem generated_succ : Generated successor.{u} := by
  apply generated_plain (l := succLeft) (r := succRight) (by decide)
  intro x C h
  rw [succ_options]
  exact successor_rule (h.1 0)

end Dissertation.Phase2.Compounds.Syntax
