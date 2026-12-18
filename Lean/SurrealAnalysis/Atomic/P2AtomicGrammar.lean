import SurrealAnalysis.Ordinals.P2LeadingAdmission
import SurrealAnalysis.Adjunction.P2CompoundHalf

/-! One-slot adjunctions in the actual finite-arity grammar. The earlier
numerator sees the current input, slot and recursive value. The earlier
denominator sees only the first two. Fixed terms require no slot. -/
noncomputable section
universe u
namespace Dissertation.Phase2.AtomicAdmission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Compounds.Syntax Cuesta
open scoped Dissertation.Phase2.Cuesta Classical
local notation "W" => omegaMap
variable {x y z : Surreal.{u}} {A : Sides.{u}}

abbrev Map1 := Surreal.{u} → Surreal.{u}
def triple (x t q : Surreal.{u}) : Inputs 3 := ![x,t,q]

structure Line where
  slot : Option Bool
  num : Op.{u} 3
  den : Op.{u} 3
  gn : Generated num
  gd : Generated den
  pos : ∀ x t, 0 < den (triple x t 0)

def fixed (g : Op.{u} 3) (h : Generated g) : Line.{u} :=
  ⟨none,g,fun _ => 1,h,.literal _,fun _ _ => zero_lt_one⟩

def useSlot (b : Bool) (g : Op.{u} 3) (h : Generated g) : Line.{u} :=
  ⟨some b,g,fun _ => 1,h,.literal _,fun _ _ => zero_lt_one⟩

def termVals (r : Line.{u}) (f : Map1.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Set Surreal.{u} :=
  match r.slot with
  | none => {r.num (triple x 0 0) / r.den (triple x 0 0)}
  | some b => (fun t => r.num (triple x t (f t)) / r.den (triple x t 0)) '' side A b

variable {I : Bool → Type} (r : ∀ b, I b → Line.{u})
abbrev Label (I : Bool → Type) := Option (ULift.{u} ((Σ b, I b) × Bool))
abbrev ar (_ : Label.{u} I) := 3
def stock : ∀ i : Label.{u} I, Op.{u} (ar i)
  | none => fun t => t 0
  | some ⟨⟨⟨b,i⟩,false⟩⟩ => (r b i).num
  | some ⟨⟨⟨b,i⟩,true⟩⟩ => (r b i).den

def arg (s : Option Bool) (rec : Bool) (i : Fin 3) : Coeff 1 (@ar.{u} I) rec :=
  match s with
  | none => .lit 0
  | some b =>
    if i = 1 then .gen (.earlier none fun _ => (0,b))
    else if i = 2 then
      match rec with
      | true => .gen (.call rfl (unary b))
      | false => .lit 0
    else .lit 0

def poly (b : Bool) (i : I b) (s : Option Bool) (rec : Bool) :
    Poly 1 (@ar.{u} I) rec :=
  .gen ⟨some ⟨(⟨b,i⟩,!rec)⟩,.lit 0,.lit 1,
    fun j _ => .lit (if j = 0 then 1 else 0),arg s rec⟩

def frac (b : Bool) (i : I b) (s : Option Bool) : Fraction 1 (@ar.{u} I) :=
  ⟨poly b i s true,poly b i s false⟩

def fam (b : Bool) : Family 1 (@ar.{u} I) :=
  ⟨ULift.{u} (I b),fun i => frac b i.down (r b i.down).slot⟩

theorem slots (b : Bool) (i : I b) (s : Option Bool) :
    (frac.{u} b i s).slots = {j | some j.2 = s} := by
  ext ⟨j,k⟩
  rw [Subsingleton.elim j 0]
  cases s <;> simp [frac,poly,Fraction.slots,Polynomial.slots,Affine.slots,arg,
    ar,Fin.exists_fin_succ,Generator.slots,Pattern.slots,unary,Set.mem_range]
  exact Eq.symm

def atOpt (s : Option Bool) (v : Supply.{u} 1) : Surreal.{u} :=
  match s with
  | none => 0
  | some c => v (0,c)

theorem calc_poly (b : Bool) (i : I b) (s : Option Bool) (f : Map1.{u})
    (a : Inputs 1) (v : Supply 1) (d : Bool) :
    (poly b i s d).value (Affine.value (stock r) (liftOne f) a v) =
      (if d then (r b i).num else (r b i).den)
        (triple (a 0) (atOpt s v) (if d && s.isSome then f (atOpt s v) else 0)) := by
  cases d <;> cases s <;>
    simp [poly,Polynomial.value,Affine.value,stock,ar,atOpt] <;>
    congr 1 <;> ext j <;> refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0))) j <;>
    simp [arg,Polynomial.value,Generator.value,stock,triple,Pattern.tuple,unary,liftOne,ar]

def vals (b : Bool) (f : Map1.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Set Surreal.{u} :=
  {z | ∃ i, z ∈ termVals (r b i) f x A}

def result (f : Map1.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨vals r false f x A,vals r true f x A⟩

theorem evaluated (b : Bool) (f : Map1.{u}) {C : Fin 1 → Sides.{u}} {a : Inputs 1}
    (p : Compounds.Eval.SetInput C a) :
    Compounds.Eval.values ((fam r b).terms (stock r) (liftOne f)) p =
      vals r b f (a 0) (C 0) := by
  ext y
  rw [mem_iff]
  change (∃ i : ULift.{u} (I b), ∃ v, Allowed C (frac b i.down (r b i.down).slot).slots v ∧
    (frac b i.down (r b i.down).slot).value (stock r) (liftOne f) a v = y) ↔ ∃ i, _
  simp only [ULift.exists,slots]
  simp only [frac,Fraction.value,Fraction.den,calc_poly,
    show (fun _ : Inputs.{u} 1 => (0 : Surreal.{u})) = liftOne (fun _ => 0) from rfl]
  apply exists_congr
  intro i
  unfold termVals
  cases (r b i).slot with
  | none =>
    simp [Allowed,atOpt,eq_comm]
  | some c =>
    simp only [atOpt,Option.isSome_some,Bool.and_true,Bool.false_and,if_true,
      Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨v,h,rfl⟩
      exact ⟨v (0,c),h (0,c) rfl,rfl⟩
    · rintro ⟨t,m,rfl⟩
      refine ⟨fun _ => t,?_,rfl⟩
      rintro ⟨j,d⟩ h
      obtain rfl : d = c := Option.some.inj h
      rw [Subsingleton.elim j 0]
      exact m

theorem generate (f : Map1.{u})
    (h : ∀ x A, Presents A x → Presents (result r f x A) (f x)) :
    Generated (liftOne f) := by
  have valid (b : Bool) (i : I b) : (frac b i (r b i).slot).Positive (stock r) := by
    intro a C _ j
    change 0 < (poly b i _ false).value (Affine.value (stock r) (liftOne (fun _ => 0)) a _)
    rw [calc_poly]
    exact (r b i).pos _ _
  refine .adj (G := stock r) (ar := ar) ⟨fam r false,fam r true⟩ ?_
    ⟨by decide,⟨fun i => valid _ i.down,fun i => valid _ i.down⟩,
      Compounds.Eval.equiv_uniformity.mp ?_⟩
  · rintro (_|⟨⟨⟨b,i⟩,_|_⟩⟩)
    · exact .coord 0
    · exact (r b i).gn
    · exact (r b i).gd
  intro a C p
  unfold Compounds.Eval.output Rule.eval
  dsimp only
  rw [evaluated,evaluated]
  exact h _ _ (p.1 0)

theorem compose {n} {g : Map1.{u}} {a : Op.{u} n} (hg : Generated (liftOne g))
    (ha : Generated a) : Generated (fun x => g (a x)) :=
  Generated.comp (a := fun _ => a) hg (fun _ => ha)

theorem iter {g : Map1.{u}} (hg : Generated (liftOne g)) (n : ℕ) :
    Generated (liftOne (g^[n])) := by
  induction n with
  | zero => exact .coord 0
  | succ n ih =>
    rw [Function.iterate_succ']
    exact compose (g := g) (a := liftOne (g^[n])) hg ih

theorem choose_gen {n} {c a b : Op.{u} n} {P : Inputs.{u} n → Prop}
    [DecidablePred P] (hc : Generated c) (eq : ∀ t, c t = if P t then 1 else 0)
    (ha : Generated a) (hb : Generated b) :
    Generated (fun t => if P t then a t else b t) := by
  have e : (fun t => if P t then a t else b t) = fun t => b t + c t * (a t - b t) := by
    ext t
    rw [eq]
    split <;> simp
  rw [e]
  exact hb.add (hc.mul (ha.sub hb))

theorem div_const {n} {a : Op.{u} n} (ha : Generated a) (k : Surreal.{u}) :
    Generated (fun t => a t / k) := by
  simp_rw [div_eq_mul_inv]
  exact ha.mul (.literal _)

end Dissertation.Phase2.AtomicAdmission
