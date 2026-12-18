import SurrealAnalysis.Hierarchy.P2SignConstruct
import SurrealAnalysis.Exponential.PositiveMaps

/-! Chapter 6. The two input-independent families of h and its recursive terms.
Each operation uses only the earlier omega map. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Growth
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.Inverse Dissertation.LeaderGraph
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)

open Compounds Compounds.Syntax
open Dissertation.SurdReview.Genetic

def stock (_ : ULift.{u} Unit) : Op 1 := Ω

def recur (b : Bool) : Fraction 1 oneArity.{u} :=
  ⟨.gen ⟨⟨()⟩,.gen (.call rfl (unary b)),.lit 0,fun _ _ => .lit 0,fun _ => .lit 0⟩,.lit 1⟩

def part (n : ℕ) : Fraction 1 oneArity.{u} :=
  ⟨.gen ⟨⟨()⟩,.lit 0,.lit (Surreal.powHalf n),fun _ _ => .lit 1,fun _ => .lit 0⟩,.lit 1⟩

def left : Family 1 oneArity.{u} :=
  ⟨ULift.{u} Bool,fun i => if i.down then recur false else ⟨.lit 0,.lit 1⟩⟩

def right : Family 1 oneArity.{u} :=
  ⟨Option (ULift.{u} ℕ),fun i => match i with | none => recur true | some n => part n.down⟩

def rule : Rule 1 oneArity.{u} := ⟨left,right⟩

def cut (f : Unary.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨insert 0 (f '' A.L), (f '' A.R) ∪ Set.range (fun n : ℕ => Surreal.powHalf n * omegaMap x)⟩

theorem mask_recur (b : Bool) : (recur.{u} b).slots = {(0,b)} := by
  ext ⟨i,d⟩
  rw [Subsingleton.elim i 0]
  simp [recur,Fraction.slots,Polynomial.slots,Affine.slots,Generator.slots,
    Pattern.slots,unary,oneArity,eq_comm]

theorem mask_part (n : ℕ) : (part.{u} n).slots = ∅ := by
  simp [part,Fraction.slots,Polynomial.slots,Affine.slots]

variable (f : Unary.{u}) {x : Inputs.{u} 1} {C : Fin 1 → Sides.{u}}

theorem recur_value (b : Bool) (v : Supply 1) (x : Inputs 1) :
    (recur b).value stock (liftOne f) x v = f (v (0,b)) := by
  simp [recur,Fraction.value,Fraction.den,Polynomial.value,Affine.value,
    Generator.value,Pattern.tuple,unary,liftOne]

theorem part_value (n : ℕ) (v : Supply 1) (x : Inputs 1) :
    (part n).value stock (liftOne f) x v = Surreal.powHalf n * omegaMap (x 0) := by
  simp [part,Fraction.value,Fraction.den,Polynomial.value,Affine.value,stock,Ω,oneArity]

theorem rule_output (p : Eval.SetInput C x) :
    Eval.output (rule.eval stock (liftOne f)) p = cut f (x 0) (C 0) := by
  unfold Eval.output rule Rule.eval cut
  dsimp only
  congr 1
  · ext y
    rw [mem_iff]
    constructor
    · rintro ⟨⟨_|_⟩,v,t,rfl⟩
      · left
        simp [left,Fraction.value,Fraction.den,Polynomial.value]
      · change Allowed C (recur false).slots v at t
        rw [mask_recur] at t
        exact .inr ⟨_,t _ rfl,(recur_value f false v x).symm⟩
    rintro (rfl|⟨a,t,rfl⟩)
    · refine ⟨⟨false⟩,fun _ => 0,?_,?_⟩
      · simp [Allowed,left,Fraction.slots,Polynomial.slots]
      simp [left,Fraction.value,Fraction.den,Polynomial.value]
    refine ⟨⟨true⟩,fun _ => a,?_,recur_value f false _ _⟩
    change Allowed C (recur false).slots _
    rw [mask_recur]
    exact fun _ h => by cases h; exact t
  · ext y
    rw [mem_iff]
    constructor
    · rintro ⟨_|⟨⟨n⟩⟩,v,t,rfl⟩
      · change Allowed C (recur true).slots v at t
        rw [mask_recur] at t
        exact .inl ⟨_,t _ rfl,(recur_value f true v x).symm⟩
      exact .inr ⟨n,(part_value f n v x).symm⟩
    rintro (⟨a,t,rfl⟩|⟨n,rfl⟩)
    · refine ⟨none,fun _ => a,?_,recur_value f true _ _⟩
      change Allowed C (recur true).slots _
      rw [mask_recur]
      exact fun _ h => by cases h; exact t
    refine ⟨some ⟨n⟩,fun _ => 0,?_,part_value f n _ _⟩
    change Allowed C (part n).slots _
    simp [Allowed,mask_part]

def h (x : Surreal.{u}) := construct stock rule (fun _ => x)

theorem h_lift : construct stock rule = liftOne h.{u} := by
  funext x
  apply congrArg (construct stock rule)
  funext i
  exact congrArg x (Fin.eq_zero i)

theorem h_presents {x : Surreal.{u}} (s : Dissertation.B025.Separated (cut h x (canonical x))) :
    Presents (cut h x (canonical x)) (h x) := by
  let a : Inputs.{u} 1 := fun _ => x
  have k := rule_output h (Eval.canonical_input a)
  have t := construction stock rule a
  rw [h_lift, Rule.cut,k] at t
  obtain ⟨y,p,_⟩ := Eval.output_exists (rule.eval stock (liftOne h))
    (Eval.canonical_input a) (k.symm ▸ s)
  rw [k] at p
  change h x = _ at t
  have e := t.trans (Syntax.read_eq p)
  exact e.symm ▸ p

end Dissertation.Phase2.Signs.Growth
