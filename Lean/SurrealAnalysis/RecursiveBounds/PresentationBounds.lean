import SurrealAnalysis.Ancestors.Generators

/-! B060/B061. Induction on a small graph of chosen presentations.
Recursion within one node is handled separately by tuple_preserves.
No least graph over all definitions of an extensional function is used. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060

inductive Rule where
  | primitive (bound : Ordinal.{u})
  | term
  | recursion

def Rule.level (r : Rule.{u}) (s : Ordinal.{u}) :=
  match r with
  | .primitive m => m
  | .term => s
  | .recursion => s+1

variable {I : Type u} {arity : I → ℕ}
    (dep : I → I → Prop) (kind : I → Rule.{u}) (wf : WellFounded dep)
    (G : ∀ i, Inputs.{u} (arity i) → Surreal.{u})

def children (i : I) (j : {j // dep j i}) := G j.val

def Valid (i : I) : Prop :=
  match kind i with
  | .primitive m => (∀ j, ¬ dep j i) ∧ Invariant (G i) m
  | .term => Built (arity := fun j : {j // dep j i} => arity j.val) (children dep G i) (G i)
  | .recursion => Nonempty (TupleOptions (arity := fun j : {j // dep j i} => arity j.val)
      (children dep G i) (G i))

def cost : I → Ordinal.{u} :=
  wf.fix (C := fun _ => Ordinal.{u}) (fun i rec =>
    (kind i).level (⨆ j : {j // dep j i}, rec j.val j.property))

def priorCost (i : I) : Ordinal.{u} :=
  ⨆ j : {j // dep j i}, cost dep kind wf j.val

theorem cost_eq (i : I) : cost dep kind wf i = (kind i).level (priorCost dep kind wf i) := by
  unfold cost
  rw [WellFounded.fix_eq]
  rfl

theorem node_bound (field : FieldTrees.{u}) (valid : ∀ i, Valid dep kind G i) (i : I) :
    Invariant (G i) (cost dep kind wf i) := by
  induction i using wf.induction with
  | h i ih =>
    have child : ∀ j : {j // dep j i}, Invariant (G j.val) (priorCost dep kind wf i) :=
      fun j => invariant_up (ih j.val j.property)
        (Ordinal.le_iSup (fun k : {k // dep k i} => cost dep kind wf k.val) j)
    have v := valid i
    unfold Valid at v
    rw [cost_eq]
    cases e : kind i with
    | primitive m =>
      rw [e] at v
      exact v.2
    | term =>
      rw [e] at v
      exact built_closed field child v
    | recursion =>
      rw [e] at v
      obtain ⟨o⟩ := v
      exact tuple_preserves o _ (field _) (fun g j => child j g)

/-- Bound all actual codes, including all dependencies. -/
def commonLevel : Ordinal.{u} := ⨆ i, cost dep kind wf i

theorem all_nodes (field : FieldTrees.{u}) (valid : ∀ i, Valid dep kind G i) :
    ∀ i, Invariant (G i) (commonLevel dep kind wf) :=
  fun i => invariant_up (node_bound dep kind wf G field valid i) (Ordinal.le_iSup _ i)

theorem all_terms (field : FieldTrees.{u}) (valid : ∀ i, Valid dep kind G i)
    {n : ℕ} {f : Inputs.{u} n → Surreal.{u}} (b : Built G f) :
    Invariant f (commonLevel dep kind wf) :=
  built_closed field (all_nodes dep kind wf G field valid) b

theorem unary_outputs (field : FieldTrees.{u}) (valid : ∀ i, Valid dep kind G i)
    {f : Surreal.{u} → Surreal.{u}} (b : Built G (liftOne f)) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑(commonLevel dep kind wf) :=
  ⟨(bridge f).1,(lift_bound f _).mp (all_terms dep kind wf G field valid b)⟩


theorem dependency_cost (valid : ∀ i, Valid dep kind G i)
    {i j} (d : dep j i) : cost dep kind wf j ≤ cost dep kind wf i := by
  have le : cost dep kind wf j ≤ priorCost dep kind wf i :=
    Ordinal.le_iSup (fun k : {k // dep k i} => cost dep kind wf k.val) ⟨j,d⟩
  have v := valid i
  unfold Valid at v
  rw [cost_eq dep kind wf i]
  cases h : kind i with
  | primitive m =>
    rw [h] at v
    exact (v.1 j d).elim
  | term => exact le
  | recursion => exact le.trans (Order.le_succ _)

/-- For presentation costs the supremum over the selected roots already
bounds every reachable code. This need not hold for the intrinsic ranks. -/
theorem root_cost (valid : ∀ i, Valid dep kind G i) (roots : Set I) {j}
    (h : j ∈ ancestors dep roots) :
    cost dep kind wf j ≤ ⨆ i : roots, cost dep kind wf i.val := by
  apply ancestors_least dep roots
    {t | cost dep kind wf t ≤ ⨆ i : roots, cost dep kind wf i.val} _ _ h
  · intro i hi
    exact Ordinal.le_iSup (fun k : roots => cost dep kind wf k.val) ⟨i,hi⟩
  · intro i hi k d
    exact (dependency_cost dep kind wf G valid d).trans hi

theorem reachable_preserved (field : FieldTrees.{u}) (valid : ∀ i, Valid dep kind G i)
    (roots : Set I) {j} (h : j ∈ ancestors dep roots) :
    Invariant (G j) (⨆ i : roots, cost dep kind wf i.val) :=
  invariant_up (node_bound dep kind wf G field valid j) (root_cost dep kind wf G valid roots h)

theorem reachable_terms (field : FieldTrees.{u}) (valid : ∀ i, Valid dep kind G i)
    (roots : Set I) {n : ℕ} {f : Inputs.{u} n → Surreal.{u}}
    (b : Built (arity := fun j : ancestors dep roots => arity j.val)
      (fun j => G j.val) f) : Invariant f (⨆ i : roots, cost dep kind wf i.val) :=
  built_closed field (fun j => reachable_preserved dep kind wf G field valid roots j.property) b

end Dissertation.SurdReview
