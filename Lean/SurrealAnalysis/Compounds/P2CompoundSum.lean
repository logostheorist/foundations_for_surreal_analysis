import SurrealAnalysis.Ancestors.P2CompoundClosure

/-! §3.1, Corollary sum-negation-calls. One predecessor slot for
each recursive option. Validity is proved for every input presentation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.Phase2.Arithmetic
open scoped Dissertation.Phase2.Cuesta Classical
variable {n : ℕ} {C : Fin n → Sides.{u}} {x : Inputs.{u} n}

def total : Op.{u} n := fun x => ∑ i, x i

def substitutions (b : Bool) (C : Fin n → Sides.{u}) (x : Inputs n) : Set Surreal :=
  {y | ∃ i a, a ∈ side (C i) b ∧ total (Function.update x i a) = y}

theorem front (x : Inputs.{u} (n+1)) (a : Surreal) :
    total (Function.update x 0 a) = a + total (Fin.tail x) := by
  simp [total,Fin.sum_univ_succ,Fin.tail,Function.update_noteq (Fin.succ_ne_zero _)]

theorem rest (x : Inputs.{u} (n+1)) (i : Fin n) (a : Surreal) :
    total (Function.update x i.succ a) = x 0 + total (Function.update (Fin.tail x) i a) := by
  have e : Fin.tail (Function.update x i.succ a) = Function.update (Fin.tail x) i a := by
    funext j
    by_cases h : j = i
    · subst j
      simp [Fin.tail]
    · simp [Fin.tail,Function.update_noteq h,Function.update_noteq (Fin.succ_injective _ |>.ne h)]
  unfold total
  rw [Fin.sum_univ_succ,Function.update_noteq (Fin.succ_ne_zero i).symm,← e]
  rfl

theorem substitutions_succ (b : Bool) (C : Fin (n+1) → Sides.{u}) (x : Inputs (n+1)) :
    substitutions b C x =
      (· + total (Fin.tail x)) '' side (C 0) b ∪
      (x 0 + ·) '' substitutions b (Fin.tail C) (Fin.tail x) := by
  ext y
  constructor
  · rintro ⟨i,a,h,rfl⟩
    cases i using Fin.cases with
    | zero => exact .inl ⟨a,h,(front x a).symm⟩
    | succ i => exact .inr ⟨_,⟨i,a,h,rfl⟩,(rest x i a).symm⟩
  · rintro (⟨a,h,rfl⟩|⟨_,⟨i,a,h,rfl⟩,rfl⟩)
    · exact ⟨0,a,h,front x a⟩
    · exact ⟨i.succ,a,h,rest x i a⟩

theorem sum_all (h : PresentsTuple C x) :
    Presents ⟨substitutions false C x,substitutions true C x⟩ (total x) := by
  induction n with
  | zero =>
    have e (b : Bool) : substitutions b C x = ∅ :=
      Set.eq_empty_iff_forall_not_mem.mpr fun _ ⟨i,_⟩ => Fin.elim0 i
    rw [e,e,show total x = 0 by simp [total]]
    exact ⟨⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
      fun _ _ => by rw [Dissertation.B060.length_zero]; exact Ordinal.zero_le _⟩
  | succ n ih =>
    rw [substitutions_succ,substitutions_succ]
    have e : total x = x 0 + total (Fin.tail x) := Fin.sum_univ_succ x
    rw [e]
    exact sum_uniform (h 0) (ih (C := Fin.tail C) (x := Fin.tail x) (fun i => h i.succ))

def changeOne (i : Fin n) (b : Bool) : Pattern n :=
  ⟨fun j => if j = i then some b else none,i,b,if_pos rfl⟩

theorem one_tuple (i : Fin n) (b : Bool) (x : Inputs.{u} n) (v : Supply n) :
    (changeOne i b).tuple x v = Function.update x i (v (i,b)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [changeOne,Pattern.tuple]
  · simp [changeOne,Pattern.tuple,h]

def callTerm (p : Pattern n) : Pol.{u} n :=
  .gen ⟨⟨()⟩,.gen (.call rfl p),.lit 0,fun _ _ => .lit 0,fun _ => .lit 0⟩

theorem call_slots (i : Fin n) (b : Bool) :
    (plain (callTerm.{u} (changeOne i b))).slots = {(i,b)} := by
  ext ⟨j,d⟩
  by_cases h : j = i <;>
    simp [plain,Fraction.slots,callTerm,Polynomial.slots,Affine.slots,Generator.slots,
      Pattern.slots,changeOne,h,eq_comm]

theorem call_value (i : Fin n) (b : Bool) (f : Op.{u} n) (x : Inputs n) (v : Supply n) :
    (plain (callTerm (changeOne i b))).value ids f x v =
      f (Function.update x i (v (i,b))) := by
  rw [plain_value]
  simp [callTerm,Polynomial.value,Affine.value,Generator.value,one_tuple]

def sumTerm (b : Bool) (i : ULift.{u} (Fin n)) := callTerm.{u} (changeOne i.down b)

theorem sum_options (h : Eval.SetInput C x) (b : Bool) :
    Eval.values ((options (sumTerm b)).terms ids total) h = substitutions b C x := by
  ext y
  rw [option_iff]
  have e (i : Fin n) : Values h total (sumTerm b ⟨i⟩) y ↔
      y ∈ (fun a => total (Function.update x i a)) '' side (C i) b :=
    slot_iff (j := (i,b)) (h := fun a => total (Function.update x i a)) (call_slots i b)
      (call_value i b total x)
  exact ⟨fun ⟨i,t⟩ => ⟨i.down,(e _).mp t⟩,fun ⟨i,t⟩ => ⟨⟨i⟩,(e i).mpr t⟩⟩

theorem generated_total (hn : 0 < n) : Generated (total.{u} (n := n)) := by
  apply generated_plain (l := sumTerm false) (r := sumTerm true) hn
  intro x C h
  unfold Eval.output Rule.eval
  dsimp only
  rw [sum_options,sum_options]
  exact sum_all h.1

def ν : Op.{u} 1 := fun x => -(x 0)
def negCall (b : Bool) (_ : ULift.{u} Unit) := callTerm.{u} (changeOne (0 : Fin 1) b)

theorem neg_options {C : Fin 1 → Sides.{u}} {x : Inputs 1} (h : Eval.SetInput C x) (b : Bool) :
    Eval.values ((options (negCall b)).terms ids ν) h = Neg.neg '' side (C 0) b := by
  ext y
  rw [option_iff]
  have e (i : ULift.{u} Unit) : Values h ν (negCall b i) y ↔ y ∈ Neg.neg '' side (C 0) b := by
    apply slot_iff (j := (0,b)) (h := Neg.neg) (call_slots 0 b)
    intro v
    simp [call_value,ν]
  exact ⟨fun ⟨i,t⟩ => (e i).mp t,fun t => ⟨⟨()⟩,(e _).mpr t⟩⟩

theorem recursive_neg : Generated ν.{u} := by
  apply generated_plain (l := negCall true) (r := negCall false) (by decide)
  intro x C h
  unfold Eval.output Rule.eval
  dsimp only
  rw [neg_options,neg_options]
  exact neg_uniform (h.1 0)

end Dissertation.Phase2.Compounds.Syntax
