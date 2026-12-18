import SurrealAnalysis.Ancestors.P2CompoundClosure
import SurrealAnalysis.Adjunction.P2CompoundAdjunction
import SurrealAnalysis.Adjunction.P2CompoundHalf

/-! The rational unit step and the natural-grid extension in the exact
grammar, including syntactic supports and all denominator checks. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.Selectors
open scoped Dissertation.Phase2.Cuesta
variable {n : ℕ} {C : Fin n → Sides.{u}} {x : Inputs n}

theorem slot_free {I : Type u} {ar : I → ℕ} {G : ∀ i, Op.{u} (ar i)} {f : Op n}
    {T : Family n ar} (p : Eval.SetInput C x)
    (s : ∀ i, (T.term i).slots = ∅)
    (val : T.index → Surreal) (e : ∀ i v, (T.term i).value G f x v = val i) :
    Eval.values (T.terms G f) p = Set.range val := by
  ext y
  rw [mem_iff]
  constructor
  · rintro ⟨i,v,_,rfl⟩
    exact ⟨i,(e i v).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,fun _ => 0,by simp [s,Allowed],e i _⟩

def variableTerm (r : Bool) : Poly 1 oneArity.{u} r :=
  .gen ⟨⟨()⟩,.lit 0,.lit 1,fun _ _ => .lit 1,fun _ => .lit 0⟩

def rational : Frac.{u} 1 :=
  ⟨variableTerm true,.add (.lit 1) (.mul (variableTerm false) (variableTerm false))⟩

theorem variable_value {f : Op.{u} 1} {x : Inputs 1} {v : Supply 1} {r : Bool} :
    (variableTerm r).value (Affine.value ids f x v) = x 0 := by
  simp [variableTerm,Polynomial.value,Affine.value,ids]

theorem rational_slots : rational.{u}.slots = ∅ := by
  ext j
  simp [rational,Fraction.slots,Polynomial.slots,variableTerm,Affine.slots]

theorem rational_positive : rational.{u}.Positive ids := by
  intro x _ _ _
  change 0 < 1 + (variableTerm false).value _ * (variableTerm false).value _
  rw [variable_value]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _)

theorem rational_value (f : Op.{u} 1) (x : Inputs 1) (v : Supply 1) :
    rational.value ids f x v = x 0 / (1+(x 0)^2) := by
  unfold Fraction.value Fraction.den
  dsimp only [rational]
  rw [Polynomial.value,Polynomial.value,Polynomial.value,variable_value,variable_value,pow_two]

def unitLeft : Family 1 oneArity.{u} := ⟨ULift.{u} Unit,fun _ => rational⟩
def emptyFamily (n : ℕ) : Family n oneArity.{u} := ⟨PEmpty,fun i => nomatch i⟩

theorem empty_values {G : ∀ i, Op.{u} (oneArity i)} {f : Op n} (p : Eval.SetInput C x) :
    Eval.values ((emptyFamily n).terms G f) p = ∅ := by
  ext y
  rw [mem_iff]
  exact ⟨fun ⟨i,_⟩ => PEmpty.elim i,fun h => False.elim h⟩

def U : Op.{u} 1 := fun x => step (x 0)

theorem generated_step : Generated U.{u} := by
  refine .adj (ar := oneArity) (G := ids) ⟨unitLeft,emptyFamily 1⟩ (fun _ => .coord (0 : Fin 1))
    ⟨by decide,⟨fun _ => rational_positive,fun i => PEmpty.elim i⟩,Eval.equiv_uniformity.mp ?_⟩
  intro x C p
  unfold Eval.output Rule.eval
  dsimp only
  rw [empty_values,slot_free (T := unitLeft) p (fun _ => rational_slots)
    (fun _ => x 0 / (1+(x 0)^2)) (fun _ v => rational_value _ _ v)]
  have e : Set.range (fun _ : unitLeft.{u}.index => x 0 / (1+(x 0)^2)) =
      {x 0 / (1+(x 0)^2)} := by
    ext y
    exact ⟨fun ⟨_,e⟩ => e.symm,fun h => ⟨⟨()⟩,Eq.symm h⟩⟩
  rw [e]
  exact (rational_step _).2

open Grid

def units : ∀ i, Op.{u} (oneArity i) := fun _ => U

def gate (i : Fin n) (a b : Surreal.{u}) : Pol n :=
  .gen ⟨⟨()⟩,.lit 0,.lit 1,
    fun _ j => .lit (if j = i then a else 0),fun _ => .lit b⟩

theorem gate_value (i : Fin n) (a b : Surreal.{u}) (f : Op n) (x : Inputs n) (v : Supply n) :
    (gate i a b).value (Affine.value units f x v) = step (a * x i + b) := by
  simp [gate,Polynomial.value,Affine.value,units,U,ite_mul]

def indicatorTerm (d : Lattice n) : List (Fin n) → Pol.{u} n
  | [] => .lit 1
  | i :: t => .mul (.mul (gate i 1 (-(d i : Surreal))) (gate i (-1) (d i))) (indicatorTerm d t)

theorem indicator_slots (d : Lattice n) (l : List (Fin n)) :
    (indicatorTerm.{u} d l).slots Affine.slots = ∅ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    ext j
    simp [indicatorTerm,Polynomial.slots,ih,gate,Affine.slots]

theorem indicator_value (d : Lattice n) (l : List (Fin n)) (f : Op.{u} n)
    (x : Inputs n) (v : Supply n) :
    (indicatorTerm d l).value (Affine.value units f x v) = weight d x l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [indicatorTerm,Polynomial.value,Polynomial.value,gate_value,gate_value,ih,
      one_mul,neg_one_mul,add_comm (-x i),← sub_eq_add_neg,← sub_eq_add_neg,weight]

def gridTerm (p : Lattice n → ℕ) (i : Index p) : Pol.{u} n :=
  .sub (.mul (.lit ((i.2.val : Surreal)+1)) (indicatorTerm i.1 (List.finRange n))) (.lit 1)

def gridLeft (p : Lattice n → ℕ) : Family n oneArity.{u} :=
  options (fun i : ULift.{u} (Index p) => gridTerm p i.down)

theorem grid_values (p : Lattice n → ℕ) (q : Eval.SetInput C x) :
    Eval.values ((gridLeft p).terms units (extension p)) q = (sides p x).L := by
  rw [slot_free q _ (fun i : ULift.{u} (Index p) => option p i.down x)]
  · ext y
    exact ⟨fun ⟨i,h⟩ => ⟨i.down,h⟩,fun ⟨i,h⟩ => ⟨⟨i⟩,h⟩⟩
  · intro i v
    change (plain (gridTerm p i.down)).value units _ _ _ = _
    unfold Fraction.value Fraction.den
    dsimp only [plain,gridTerm]
    simp only [Polynomial.value,indicator_value,div_one]
    rfl
  · intro i
    change (plain (gridTerm p i.down)).slots = _
    simp [plain,Fraction.slots,gridTerm,Polynomial.slots,indicator_slots]

theorem generated_grid (p : Lattice n → ℕ) : Generated (extension.{u} p) := by
  cases n with
  | zero =>
    let d : Lattice 0 := fun i => Fin.elim0 i
    have e : extension.{u} p = (fun _ => (p d : Surreal.{u})) := by
      funext x
      rw [show x = point d from funext fun i => Fin.elim0 i]
      exact on_grid p d
    rw [e]
    exact .literal _
  | succ n =>
    refine .adj (ar := oneArity) (G := units) ⟨gridLeft p,emptyFamily _⟩ (fun _ => generated_step)
      ⟨Nat.succ_pos _,⟨?_,fun i => PEmpty.elim i⟩,Eval.equiv_uniformity.mp ?_⟩
    · intro _ _ _ _ _
      exact zero_lt_one
    · intro x C q
      unfold Eval.output Rule.eval
      dsimp only
      rw [empty_values,grid_values]
      exact evaluates p x

end Dissertation.Phase2.Compounds.Syntax
