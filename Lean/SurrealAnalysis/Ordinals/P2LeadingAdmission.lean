import SurrealAnalysis.Ordinals.P2GeneticLeading
import SurrealAnalysis.Ordinals.P2SignIndicators
import SurrealAnalysis.Hierarchy.P2SignHierarchy

/-! B218. Exact individual adjunctions, with the syntactic support
computed before simplification. The ambient quotient is Mathlib's Surreal. -/
noncomputable section
universe u
namespace Dissertation.Phase2.GeneticLeading
open Dissertation.SurdReview Dissertation.Selectors
open Dissertation.Phase2.Compounds.Syntax
open scoped Dissertation.Phase2.Cuesta Classical

theorem max_gen : Generated (binary (fun x y : Surreal.{u} => max x y)) := by
  simp_rw [← fun x y : Surreal.{u} => (selectors x y).1]
  exact Signs.Ranks.generated_selectors.2.1

theorem apply_two {n : ℕ} {g : Genetic.Op.{u} 2} {a b : Genetic.Op.{u} n}
    (h : Generated g) (ha : Generated a) (hb : Generated b) :
    Generated (fun x => g (fun i => pair a b i x)) := by
  apply Generated.comp (a := pair a b) h
  intro i
  unfold pair
  split
  · exact ha
  · exact hb

theorem clamp_gen {n} (i : Fin n) : Generated (fun x : Inputs.{u} n => p (x i)) :=
  apply_two max_gen (.literal 1) (.coord i)

def trials (n : ULift.{u} ℕ) : Genetic.Op.{u} 2 := binary (fun a b => trial a b n.down)
theorem trials_gen (n : ULift.{u} ℕ) : Generated (trials n) := by
  have a : Generated (fun x : Inputs.{u} 2 => n.down * p (x 1) - p (x 0)) :=
    Generated.sub (Generated.mul (.literal _) (clamp_gen 1)) (clamp_gen 0)
  exact Generated.sub (.comp (a := fun _ x => n.down * p (x 1) - p (x 0))
    generated_step (fun _ => a)) (.literal 1)

def two {I : Type u} (_ : I) := 2
def checkTerm (n : ULift.{u} ℕ) : Fraction 2 (@two (ULift.{u} ℕ)) :=
  ⟨.gen ⟨n,.lit 0,.lit 1,fun i j => .lit (if i = j then 1 else 0),fun _ => .lit 0⟩,.lit 1⟩

def checkRule : Rule 2 (@two (ULift.{u} ℕ)) :=
  ⟨⟨_,checkTerm⟩,⟨PEmpty,fun i => nomatch i⟩⟩

theorem checkValue (n : ULift.{u} ℕ) (x : Inputs.{u} 2) (s : Supply 2) :
    (checkTerm n).value trials (binary test) x s = trial (x 0) (x 1) n.down := by
  simp [Fraction.value,Fraction.den,checkTerm,Polynomial.value,Affine.value,
    trials,binary,two,Fin.sum_univ_two]

theorem test_generated : Generated (binary test.{u}) := by
  refine .adj (G := trials) (ar := two) checkRule trials_gen ⟨by decide,
    ⟨fun _ _ _ _ _ => zero_lt_one,fun i => nomatch i⟩,Compounds.Eval.equiv_uniformity.mp ?_⟩
  intro x C q
  have eq : Compounds.Eval.output (checkRule.eval trials (binary test)) q = tests (x 0) (x 1) := by
    unfold Compounds.Eval.output Rule.eval tests
    dsimp only
    congr 1
    · ext y
      rw [mem_iff]
      constructor
      · rintro ⟨n,s,_,rfl⟩
        exact ⟨n.down,(checkValue n x s).symm⟩
      · rintro ⟨n,rfl⟩
        refine ⟨⟨n⟩,fun _ => 0,?_,checkValue _ _ _⟩
        simp [Allowed,checkRule,checkTerm,Fraction.slots,Polynomial.slots,Affine.slots]
    · ext y
      rw [mem_iff]
      exact ⟨fun ⟨i,_⟩ => PEmpty.elim i,fun h => False.elim h⟩
  rw [eq]
  exact tests_uniform _ _

inductive Key : Type u
  | raw | clamp | gate
abbrev ar := @two Key.{u}
def ops : ∀ i, Genetic.Op.{u} (ar i)
  | .raw => fun x => x (0 : Fin 2)
  | .clamp => fun x => p (x (0 : Fin 2))
  | .gate => binary test

theorem ops_gen (i : Key.{u}) : Generated (ops i) := by
  cases i with
  | raw => exact .coord (0 : Fin 2)
  | clamp => exact clamp_gen (0 : Fin 2)
  | gate => exact test_generated

abbrev K := Coeff 1 ar.{u} true
abbrev P := Poly 1 ar.{u} true
def atSlot (b : Bool) (k : Key.{u}) : K := .gen (.earlier k fun _ => (0,b))
def tag (b : Bool) : Fin 2 := if b then 0 else 1
def option (b : Bool) : Fraction 1 ar.{u} :=
  let c := atSlot b Key.clamp
  let t : K := .gen (.call rfl (unary b))
  let factor : K := if b then .add t t else .mul t (.lit (1/2))
  ⟨.gen ⟨Key.gate,c,.sub factor c,
    fun i _ => .lit (if i = tag b then 0 else 1),
    fun i => if i = tag b then atSlot b Key.raw else .lit 0⟩,.lit 1⟩

def f : Genetic.Op.{u} 1 := fun x => M (x 0)
theorem slots (b : Bool) : (option.{u} b).slots = {(0,b)} := by
  ext ⟨i,d⟩
  rw [Subsingleton.elim i 0]
  cases b <;> cases d <;>
    simp [option,atSlot,Fraction.slots,Polynomial.slots,Affine.slots,Generator.slots,
      Pattern.slots,unary,ar,two,Set.mem_range,tag] <;> intro j <;> split <;> simp [Polynomial.slots,Generator.slots]

def opt : Bool → Surreal.{u} → Surreal.{u} → Surreal.{u}
  | false => L
  | true => R

theorem value (b : Bool) (x : Inputs.{u} 1) (s : Supply 1) :
    (option b).value ops f x s = opt b (x 0) (s (0,b)) := by
  cases b <;>
    simp [option,atSlot,Fraction.value,Fraction.den,Polynomial.value,Affine.value,
      Generator.value,Pattern.tuple,unary,ops,f,binary,tag,ar,two,opt,L,R,test] <;>
    split <;> simp [div_eq_mul_inv]

def leftTerm : ULift.{u} Bool → Fraction 1 ar.{u}
  | ⟨false⟩ => ⟨.lit 0,.lit 1⟩
  | ⟨true⟩ => option false
def rule : Rule 1 ar.{u} := ⟨⟨_,leftTerm⟩,⟨ULift.{u} Unit,fun _ => option true⟩⟩
variable {C : Fin 1 → Sides.{u}} {x : Inputs.{u} 1}

theorem occurrence (b : Bool) (y : Surreal.{u}) :
    (∃ s, Allowed C (option b).slots s ∧ (option b).value ops f x s = y) ↔
      y ∈ opt b (x 0) '' side (C 0) b := by
  rw [slots]
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨s (0,b),h _ rfl,(value b x s).symm⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨fun _ => t,?_,value _ _ _⟩
    rintro j rfl
    exact ht

theorem evaluated (q : Compounds.Eval.SetInput C x) :
    Compounds.Eval.output (rule.eval ops f) q = sides (x 0) (C 0) := by
  unfold Compounds.Eval.output Rule.eval sides
  dsimp only
  congr 1
  · ext y
    rw [mem_iff]
    constructor
    · rintro ⟨⟨_|_⟩,h⟩
      · obtain ⟨s,_,rfl⟩ := h
        left
        simp [rule,leftTerm,Fraction.value,Fraction.den,Polynomial.value]
      · exact .inr ((occurrence false y).mp h)
    · rintro (rfl|h)
      · refine ⟨⟨false⟩,fun _ => 0,?_,?_⟩
        · simp [Allowed,rule,leftTerm,Fraction.slots,Polynomial.slots]
        · simp [rule,leftTerm,Fraction.value,Fraction.den,Polynomial.value]
      · exact ⟨⟨true⟩,(occurrence false y).mpr h⟩
  · ext y
    rw [mem_iff]
    exact ⟨fun ⟨_,h⟩ => (occurrence true y).mp h,
      fun h => ⟨⟨()⟩,(occurrence true y).mpr h⟩⟩

theorem M_generated : Generated f.{u} := by
  refine .adj (G := ops) (ar := ar) rule ops_gen ⟨by decide,
    ⟨?_,fun _ _ _ _ _ => zero_lt_one⟩,Compounds.Eval.equiv_uniformity.mp ?_⟩
  · rintro ⟨_|_⟩ <;> exact fun _ _ _ _ => zero_lt_one
  intro x C q
  rw [evaluated q]
  exact uniform (q.1 0)

open Signs.Ranks (pvr_iff)
open Signs.Veblen (Phi canonical_hierarchy application)
open Dissertation.B060 Ordinal

theorem J_generated : Generated (liftOne J.{u}) := by
  have a : Generated (fun x : Inputs.{u} 1 => |x 0|) := by
    simp_rw [abs_eq_max_neg,← zero_sub ( _ : Surreal.{u})]
    exact apply_two max_gen (.coord 0) (Generated.sub (.literal 0) (.coord 0))
  exact .comp (a := fun _ x => |x 0|) M_generated (fun _ => a)

def counter := Phi (1 : Ordinal.{u}) ∘ J

theorem counter_generated : Generated (liftOne counter.{u}) :=
  .comp (a := fun _ x => J (x 0)) (application 1).2.2.1 (fun _ => J_generated)

theorem continuous (e : Surreal.{u}) (h : 0 < e) :
    ∃ d : Surreal, 0 < d ∧ ∀ x y, |x-y| < d → |counter x - counter y| < e := by
  refine ⟨1,one_pos,fun x y l => ?_⟩
  simp only [counter,Function.comp_apply,locally_constant l,_root_.sub_self,abs_zero,h]

theorem failure (d : Ordinal.{u}) (hd : d < eps d) : ¬ PVR counter d ≤ ↑(0 : Ordinal.{u}) := by
  intro h
  have l := (pvr_iff counter d 0).mp h (toSurreal (omega0 ^ d))
  have t := phi_fixed (a := 1) (b := 0) zero_lt_one d
  rw [phi_zero] at t
  have small : omega0 ^ d < eps d := ((isNormal_opow one_lt_omega0).strictMono hd).trans_eq t
  rw [length_ordinal,zero_add] at l
  have u := l small
  have j : J (toSurreal (omega0 ^ d)) = toSurreal (omega0 ^ d) := by
    rw [← Dissertation.Passing.omega_ordinal]
    apply fixed
    rw [← Dissertation.B049.emb_zero]
    exact toSurreal.monotone (Ordinal.zero_le _)
  unfold counter at u
  rw [Function.comp_apply,j,canonical_hierarchy.agrees 1 _,length_ordinal] at u
  exact u.not_le ((phi_normal 1).monotone (isNormal_opow one_lt_omega0).le_apply)

theorem cofinal_failure (g : Ordinal.{u}) : ∃ d ≥ g, PVR counter d ≠ 0 := by
  let d := Order.succ g
  have h : IsLimit (eps d) := by
    have t := phi_fixed (a := 1) (b := 0) zero_lt_one d
    rw [phi_zero] at t
    change IsLimit (phi 1 d)
    rw [← t]
    exact isLimit_opow_left isLimit_omega0 (phi_pos zero_lt_one d).ne'
  have l := (phi_normal 1).strictMono (Order.lt_succ g)
  have s : d < eps d := h.succ_lt ((phi_normal 1).le_apply.trans_lt l)
  exact ⟨d,Order.le_succ _,fun e => failure d s e.le⟩

end Dissertation.Phase2.GeneticLeading
