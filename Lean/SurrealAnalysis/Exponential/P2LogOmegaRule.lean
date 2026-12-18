import SurrealAnalysis.Hierarchy.P2SignConstruct
import SurrealAnalysis.Adjunction.P2CompoundBasic

/-! §6.3, Correction 37. The unary recursion for the logarithm of a
monomial. Every index is positive. The single earlier map is omega. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.LogOmega
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 (length)
open Cuesta (omega_multiple_lt omega_pos)
open Dissertation.CutReview (om_strict)
open scoped Dissertation.Phase2.Cuesta
open Syntax

abbrev Map := Surreal.{u} → Surreal.{u}

def gap (x : Surreal.{u}) (n : ℕ) := omegaMap (x / (n+1 : Surreal.{u}))

def cut (f : Map.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | (∃ l ∈ A.L, ∃ n : ℕ, z = f l + (n+1 : Surreal)) ∨
      ∃ r ∈ A.R, ∃ n, z = f r - gap (r-x) n},
   {z | (∃ r ∈ A.R, ∃ n : ℕ, z = f r - (n+1 : Surreal)) ∨
      ∃ l ∈ A.L, ∃ n, z = f l + gap (x-l) n}⟩

def stock (i : ULift.{u} Bool) : Op.{u} 1 := if i.down then Ω else fun x => x 0
abbrev ar (_ : ULift.{u} Bool) := 1

def delta (b : Bool) (n : ℕ) : Poly 1 ar.{u} true :=
  let c := (n+1 : Surreal.{u})⁻¹
  let k := if b then -c else c
  .gen ⟨⟨true⟩,.lit 0,.lit 1,fun _ _ => .lit k,
    fun _ => .mul (.lit (-k)) (.gen (.earlier ⟨false⟩ (fun _ => (0,b))))⟩

def term (upper b : Bool) (n : ℕ) : Fraction 1 ar.{u} :=
  let y : Poly 1 ar.{u} true :=
    .gen ⟨⟨false⟩,.gen (.call rfl (unary b)),.lit 0,fun _ _ => .lit 0,fun _ => .lit 0⟩
  let d := if upper = b then Syntax.Polynomial.lit (n+1 : Surreal.{u}) else delta b n
  ⟨if b then .sub y d else .add y d,.lit 1⟩

def family (upper : Bool) : Syntax.Family 1 ar.{u} :=
  ⟨ULift.{u} (Bool × ℕ), fun i => term upper i.down.1 i.down.2⟩

def rule : Syntax.Rule 1 ar.{u} := ⟨family false,family true⟩

theorem slots (upper b : Bool) (n : ℕ) : (term.{u} upper b n).slots = {(0,b)} := by
  ext ⟨i,d⟩
  rw [Subsingleton.elim i 0]
  cases upper <;> cases b <;> cases d <;>
    simp [term,delta,Fraction.slots,Polynomial.slots,Affine.slots,Generator.slots,
      Pattern.slots,unary,ar]

def value (f : Map.{u}) (x a : Surreal.{u}) (n : ℕ) : Bool → Bool → Surreal.{u}
  | false,false => f a + (n+1 : Surreal)
  | false,true => f a - gap (a-x) n
  | true,false => f a + gap (x-a) n
  | true,true => f a - (n+1 : Surreal)

theorem eval_term (f : Map.{u}) (x : Inputs 1) (v : Supply 1) (upper b : Bool) (n : ℕ) :
    (term upper b n).value stock (liftOne f) x v = value f (x 0) (v (0,b)) n upper b := by
  cases upper <;> cases b <;>
    simp [value,term,delta,Fraction.value,Fraction.den,Polynomial.value,Affine.value,
      Generator.value,Pattern.tuple,unary,liftOne,stock,ar,Ω,gap,div_eq_mul_inv]
  all_goals (congr 2; ring)

theorem side_iff (f : Map.{u}) {x : Inputs 1} {C : Fin 1 → Sides}
    (p : Eval.SetInput C x) (u : Bool) (z : Surreal.{u}) :
    z ∈ Eval.values ((family u).terms stock (liftOne f)) p ↔
      (∃ a ∈ (C 0).L, ∃ n, z = value f (x 0) a n u false) ∨
      (∃ a ∈ (C 0).R, ∃ n, z = value f (x 0) a n u true) := by
  rw [mem_iff]
  constructor
  · rintro ⟨⟨⟨b,n⟩⟩,v,t,rfl⟩
    change Allowed C (term u b n).slots v at t
    rw [slots] at t
    cases b
    · exact .inl ⟨_,t _ rfl,n,eval_term _ _ _ _ _ _⟩
    exact .inr ⟨_,t _ rfl,n,eval_term _ _ _ _ _ _⟩
  rintro (⟨a,h,n,rfl⟩|⟨a,h,n,rfl⟩)
  · refine ⟨⟨false,n⟩,fun _ => a,?_,eval_term _ _ _ _ _ _⟩
    change Allowed C (term u false n).slots _
    rw [slots]
    exact fun _ e => by cases e; exact h
  refine ⟨⟨true,n⟩,fun _ => a,?_,eval_term _ _ _ _ _ _⟩
  change Allowed C (term u true n).slots _
  rw [slots]
  exact fun _ e => by cases e; exact h

theorem output (f : Map.{u}) {x : Inputs 1} {C : Fin 1 → Sides}
    (p : Eval.SetInput C x) :
    Eval.output (rule.eval stock (liftOne f)) p = cut f (x 0) (C 0) := by
  unfold Eval.output rule Syntax.Rule.eval cut
  dsimp only
  congr 1
  · exact Set.ext (side_iff f p false)
  exact Set.ext fun z => (side_iff f p true z).trans or_comm

def L (x : Surreal.{u}) := construct stock rule (fun _ => x)

def Good (f : Map.{u}) (x : Surreal.{u}) := Presents (cut f x (canonical x)) (f x)

theorem good_of_separated {x : Surreal.{u}} (h : Dissertation.B025.Separated (cut L x (canonical x))) :
    Good L x := by
  have e : construct stock rule = liftOne L.{u} := by
    funext a
    apply congrArg (construct stock rule)
    funext i
    exact congrArg a (Fin.eq_zero i)
  let a : Inputs.{u} 1 := fun _ => x
  have k := output L (Eval.canonical_input a)
  have t := construction stock rule a
  rw [e,Syntax.Rule.cut,k] at t
  obtain ⟨y,p,_⟩ := Eval.output_exists (rule.eval stock (liftOne L))
    (Eval.canonical_input a) (k.symm ▸ h)
  rw [k] at p
  change L x = _ at t
  unfold Good
  exact (t.trans (Syntax.read_eq p)).symm ▸ p

end Dissertation.Phase2.Compounds.LogOmega
