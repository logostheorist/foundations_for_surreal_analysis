import SurrealAnalysis.Hierarchy.P2SignVeblenBounds
import SurrealAnalysis.Ancestors.P2SignAncestors

/-! The exact independent-adjunction grammar for the hierarchy. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

open Compounds Compounds.Syntax
open Dissertation.SurdReview.Genetic
variable {I : Type u}

def arity (_ : List I) := 1
def stock (G : I → Unary.{u}) (w : List I) : Op (arity w) := liftOne (word G w)

def arg : Option Bool → Coeff 1 (@arity I) true
  | none => .lit 0
  | some b => .mul (.lit (if b then 1/2 else 2)) (.gen (.call rfl (unary b)))

def term (w : List I) (b : Option Bool) : Fraction 1 (@arity I) :=
  ⟨.gen ⟨w,.lit 0,.lit 1,fun _ _ => .lit 0,fun _ => arg b⟩,.lit 1⟩

def left (I : Type u) : Family 1 (@arity I) :=
  ⟨List I × Bool,fun i => term i.1 (if i.2 then some false else none)⟩

def right (I : Type u) : Family 1 (@arity I) :=
  ⟨List I,fun w => term w (some true)⟩

def rule (I : Type u) : Rule 1 (@arity I) := ⟨left I,right I⟩

theorem mask_none (w : List I) : (term w none).slots = ∅ := by
  simp [term,Fraction.slots,Polynomial.slots,Affine.slots,arg]

theorem mask_call (w : List I) (b : Bool) : (term w (some b)).slots = {(0,b)} := by
  ext ⟨i,d⟩
  rw [Subsingleton.elim i 0]
  simp [term,Fraction.slots,Polynomial.slots,Affine.slots,arg,Generator.slots,
    Pattern.slots,unary,arity,eq_comm]

variable (G : I → Unary.{u}) (f : Unary.{u})
variable {x : Inputs.{u} 1} {C : Fin 1 → Sides.{u}}

theorem term_value (w : List I) (b : Option Bool) (v : Supply 1) (x : Inputs 1) :
    (term w b).value (stock G) (liftOne f) x v =
      word G w (match b with
        | none => 0
        | some false => 2*f (v (0,false))
        | some true => f (v (0,true))/2) := by
  rcases b with _|(_|_) <;>
    simp [term,Fraction.value,Fraction.den,Polynomial.value,Affine.value,
      Generator.value,Pattern.tuple,arity,arg,unary,stock,liftOne,div_eq_mul_inv,mul_comm]

theorem rule_output (p : Eval.SetInput C x) :
    Eval.output ((rule I).eval (stock G) (liftOne f)) p = cut G f (C 0) := by
  unfold Eval.output rule Rule.eval cut
  dsimp only
  congr 1
  · ext y
    rw [mem_iff]
    constructor
    · rintro ⟨⟨w,_|_⟩,v,q,rfl⟩
      · exact ⟨w,0,.inl rfl,(term_value G f w none v x).symm⟩
      · change Allowed C (term w (some false)).slots v at q
        rw [mask_call] at q
        exact ⟨w,_,.inr ⟨_,q _ rfl,rfl⟩,(term_value G f w (some false) v x).symm⟩
    rintro ⟨w,z,h,rfl⟩
    rcases h with rfl|⟨a,t,rfl⟩
    · refine ⟨⟨w,false⟩,fun _ => 0,?_,term_value G f w none _ _⟩
      change Allowed C (term w none).slots _
      simp [Allowed,mask_none]
    refine ⟨⟨w,true⟩,fun _ => a,?_,term_value G f w (some false) _ _⟩
    change Allowed C (term w (some false)).slots _
    rw [mask_call]
    exact fun _ h => by cases h; exact t
  · ext y
    rw [mem_iff]
    constructor
    · rintro ⟨w,v,h,rfl⟩
      change Allowed C (term w (some true)).slots v at h
      rw [mask_call] at h
      exact ⟨w,_,⟨_,h _ rfl,rfl⟩,(term_value G f w (some true) v x).symm⟩
    rintro ⟨w,z,⟨a,t,rfl⟩,rfl⟩
    refine ⟨w,fun _ => a,?_,term_value G f w (some true) _ _⟩
    change Allowed C (term w (some true)).slots _
    rw [mask_call]
    exact fun _ h => by cases h; exact t

theorem Canonical.accepted {F : Maps.{u}} (k : Canonical F) {a : Ordinal.{u}} (h : 0 < a) :
    Accepted (stock (earlier F a)) (Veblen.rule (Idx a)) (liftOne (F a)) := by
  refine ⟨by decide,⟨fun _ _ _ _ _ => zero_lt_one,fun _ _ _ _ _ => zero_lt_one⟩,
    Eval.equiv_uniformity.mp ?_⟩
  intro x C p
  rw [rule_output]
  exact k.presents h (p.1 0)

theorem omega_accepted :
    Accepted ids (⟨options omegaLeft,options omegaRight⟩ : Rule 1 oneArity.{u}) Ω := by
  refine ⟨by decide,⟨fun _ => plain_positive _,fun _ => plain_positive _⟩,
    Eval.equiv_uniformity.mp ?_⟩
  intro x C p
  rw [omega_options]
  exact positive_uniform (p.1 0)

end Dissertation.Phase2.Signs.Veblen
