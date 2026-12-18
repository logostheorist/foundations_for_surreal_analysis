import SurrealAnalysis.Exponential.P2ExpStock

/-! The four families use one option each. The constant Left zero
requires no slot. All denominator estimates hold on arbitrary supplies. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.GuardComparison Dissertation.ExpOptions
open scoped Dissertation.Phase2.Cuesta
open Syntax

def call (b : Bool) : Poly 1 ar.{u} true :=
  .gen ⟨.ident,.gen (.call rfl (unary b)),.lit 0,fun _ _ => .lit 0,fun _ => .lit 0⟩

def fallback : Poly 1 ar.{u} true :=
  .gen ⟨.bound,.lit 0,.lit 1,fun _ _ => .lit 1,fun _ => .lit 0⟩

/-- Below the cut evaluate at x minus the option, above it at the
option minus x. The option itself is read through the identity. -/
def diff {r : Bool} (i : Name.{u}) (b upper : Bool) : Poly 1 ar r :=
  let t : Coeff 1 ar r := .gen (.earlier .ident (fun _ => (0,b)))
  .gen ⟨i,.lit 0,.lit 1,fun _ _ => .lit (if upper then -1 else 1),
    fun _ => if upper then t else .sub (.lit 0) t⟩

def lower (n : ℕ) : Fraction 1 ar.{u} :=
  ⟨.mul (call false) (diff (.poly n) false false),.lit (F n)⟩

def lowerOdd (n : ℕ) : Fraction 1 ar.{u} :=
  let j := 2*n+1
  ⟨.mul (.mul (call true) (diff (.test j) true false)) (diff (.poly j) true false),.lit (F j)⟩

def upper (n : ℕ) : Fraction 1 ar.{u} :=
  ⟨.mul (call true) (.lit (F n)),diff (.safe n) true true⟩

def quotient (n : ℕ) : Fraction 1 ar.{u} :=
  let j := 2*n+1
  let s := fun r => diff (r := r) (.test j) false true
  ⟨.add (.mul (s true) (.mul (call false) (.lit (F j))))
      (.mul (.sub (.lit 1) (s true)) fallback),
    .add (.mul (s false) (diff (.poly j) false true)) (.sub (.lit 1) (s false))⟩

def rule : Syntax.Rule 1 ar.{u} where
  left := ⟨Option (ULift.{u} (Bool × ℕ)),fun i => match i with
    | none => ⟨.lit 0,.lit 1⟩
    | some ⟨false,n⟩ => lower n
    | some ⟨true,n⟩ => lowerOdd n⟩
  right := ⟨ULift.{u} (Bool × ℕ),fun i => if i.down.1 then upper i.down.2 else quotient i.down.2⟩

theorem masks (n : ℕ) :
    (lower.{u} n).slots = {(0,false)} ∧ (lowerOdd.{u} n).slots = {(0,true)} ∧
    (upper.{u} n).slots = {(0,true)} ∧ (quotient.{u} n).slots = {(0,false)} := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext ⟨i,d⟩ <;> rw [Subsingleton.elim i 0] <;> cases d <;>
    simp [lower,lowerOdd,upper,quotient,call,diff,fallback,Fraction.slots,Polynomial.slots,
      Affine.slots,Generator.slots,Pattern.slots,unary,ar]

variable (E : Surreal.{u} → Surreal.{u}) (x : Inputs.{u} 1) (v : Supply.{u} 1) (n : ℕ)

theorem upper_den : (upper n).den stock x v = P (max (v (0,true) - x 0) 0) n := by
  simp [upper,diff,Fraction.den,Polynomial.value,Affine.value,Generator.value,stock,ar,sub_eq_neg_add]

theorem quotient_den : (quotient n).den stock x v = denom (P (v (0,false) - x 0) (2*n+1)) := by
  simp [quotient,diff,Fraction.den,Polynomial.value,Affine.value,Generator.value,stock,ar,
    denom,sub_eq_neg_add]

theorem valid : rule.{u}.valid stock := by
  constructor
  · rintro (_|⟨⟨_|_,n⟩⟩) _ _ _ _
    · exact zero_lt_one
    · exact F_pos n
    exact F_pos (2*n+1)
  rintro ⟨⟨_|_,n⟩⟩ x _ _ a
  · change 0 < (quotient n).den stock x _
    rw [quotient_den]
    exact denominator_pos _
  change 0 < (upper n).den stock x _
  rw [upper_den]
  exact (safe_first _ _).1

theorem lower_value : (lower n).value stock (liftOne E) x v =
    E (v (0,false)) * P (x 0 - v (0,false)) n / F n := by
  simp [lower,call,diff,Fraction.value,Fraction.den,Polynomial.value,Affine.value,
    Generator.value,Pattern.tuple,unary,liftOne,stock,ar,sub_eq_add_neg]

theorem odd_value : (lowerOdd n).value stock (liftOne E) x v =
    let b := P (x 0 - v (0,true)) (2*n+1)
    E (v (0,true)) * step b * b / F (2*n+1) := by
  simp [lowerOdd,call,diff,Fraction.value,Fraction.den,Polynomial.value,Affine.value,
    Generator.value,Pattern.tuple,unary,liftOne,stock,ar,sub_eq_add_neg]

theorem upper_value (h : x 0 < v (0,true)) : (upper n).value stock (liftOne E) x v =
    E (v (0,true)) * F n / P (v (0,true) - x 0) n := by
  rw [Fraction.value,upper_den,(safe_first _ _).2 (sub_pos.mpr h)]
  simp [upper,call,Polynomial.value,Affine.value,Generator.value,Pattern.tuple,unary,liftOne]

theorem quotient_value : (quotient n).value stock (liftOne E) x v =
    let d := P (v (0,false) - x 0) (2*n+1)
    num (E (v (0,false)) * F (2*n+1)) d (cap (x 0)) / denom d := by
  rw [Fraction.value,quotient_den]
  simp [quotient,call,diff,fallback,Polynomial.value,Affine.value,Generator.value,
    Pattern.tuple,unary,liftOne,stock,ar,num,sub_eq_neg_add]

end Dissertation.Phase2.Compounds.Exponential
