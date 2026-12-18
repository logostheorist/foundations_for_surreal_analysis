import SurrealAnalysis.Initial.P2CuestaInitialRoots

/-! A small set of surreal parameters sits inside a small, initial,
root-closed subfield. More generally the construction of Proposition O
with a small family of operations preserves smallness. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
universe v
open Polynomial
variable {F : Subfield Surreal.{u}} {K : Type v} [LinearOrderedField K] {i : F →+* K} {a : K}

open Dissertation.Phase2.Witness.Hull (Operations Over Rules stage union field RootClosed)

theorem small_polynomials (S : Set Surreal.{u}) [Small.{u} S] :
    Small.{u} {p : Polynomial Surreal.{u} // Over S p} := by
  have mem (p : {p : Polynomial Surreal.{u} // Over S p}) (n : ℕ) : p.val.coeff n ∈ insert 0 S := by
    by_cases h : p.val.coeff n = 0
    · exact Or.inl h
    exact Or.inr (p.property n (mem_support_iff.2 h))
  apply small_of_injective (f := fun p n => (⟨_,mem p n⟩ : (insert 0 S : Set Surreal)))
  intro p q e
  exact Subtype.ext (Polynomial.ext fun n => congrArg Subtype.val (congrFun e n))

theorem small_rules (G : Operations.{u}) (S : Set Surreal.{u}) [Small.{u} S] :
    Small.{u} {x : Surreal.{u} // Rules G S x} := by
  let P := {p : Polynomial Surreal.{u} // Over S p}
  have : Small.{u} P := small_polynomials S
  let R (p : P) := (p.val.roots.toFinset : Set Surreal)
  have : ∀ p, Small.{u} (R p) := fun p =>
    small_of_injective (Fintype.equivFin (R p)).injective
  let seg (x : S) := {y | Prior y x.val}
  have : ∀ x, Small.{u} (seg x) := fun x => predecessor_small x.val
  let apps (i : G.index) := Set.range fun t : Fin (G.arity i) → S => G.eval i (fun j => (t j).val)
  have : ∀ i, Small.{u} (apps i) := fun _ => small_range _
  let C := S ∪ ({0} ∪ ({1} ∪ ((Neg.neg '' S) ∪
    (Set.range (fun t : S × S => t.1.val + t.2.val) ∪
    (Set.range (fun t : S × S => t.1.val * t.2.val) ∪ ((Inv.inv '' S) ∪
    ((⋃ x, seg x) ∪ ((⋃ i, apps i) ∪ (⋃ p, R p)))))))))
  have : Small.{u} C := by unfold C; infer_instance
  apply small_of_injective (Set.inclusion_injective (s := {x | Rules G S x}) (t := C) _)
  intro x h
  unfold C
  simp only [Set.mem_union]
  cases h with
  | retain h => exact .inl h
  | zero => exact .inr (.inl rfl)
  | one => exact .inr (.inr (.inl rfl))
  | neg m => exact .inr (.inr (.inr (.inl ⟨_,m,rfl⟩)))
  | add m n => exact .inr (.inr (.inr (.inr (.inl ⟨(⟨_,m⟩,⟨_,n⟩),rfl⟩))))
  | mul m n => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨(⟨_,m⟩,⟨_,n⟩),rfl⟩)))))
  | inv m _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,m,rfl⟩))))))
  | segment m p =>
    right;right;right;right;right;right;right;left
    exact Set.mem_iUnion.2 ⟨⟨_,m⟩,p⟩
  | app i t m =>
    right;right;right;right;right;right;right;right;left
    exact Set.mem_iUnion.2 ⟨i,fun j => ⟨_,m j⟩,rfl⟩
  | root p x nz c e =>
    right;right;right;right;right;right;right;right;right
    exact Set.mem_iUnion.2 ⟨⟨p,c⟩,Multiset.mem_toFinset.2 ((mem_roots nz).2 e)⟩

theorem field_small (G : Operations.{u}) (S : Set Surreal.{u}) [Small.{u} S] :
    Small.{u} (field G S) := by
  have s (n : ℕ) : Small.{u} (Witness.Hull.stage G S n) := by
    induction n with
    | zero => exact ‹Small.{u} S›
    | succ n h => exact small_rules G (Witness.Hull.stage G S n)
  exact small_iUnion.{u} (Witness.Hull.stage G S)

def emptyOps : Operations.{u} := ⟨PEmpty,PEmpty.elim,fun i => i.elim⟩

theorem small_field (S : Set Surreal.{u}) [Small.{u} S] :
    ∃ F : Subfield Surreal.{u}, Small.{u} F ∧ S ⊆ F ∧ Initial F ∧ RootClosed F := by
  let F := field emptyOps S
  refine ⟨F,field_small _ _,Witness.Hull.included _ _,?_,?_⟩
  · exact (initial_iff _).2 ((Signs.Tree.initial_iff _ _).2
      (fun _ h _ p => Witness.Hull.initial _ _ p h))
  · exact fun _ n c _ e => Witness.Hull.roots n c e

end Dissertation.Phase2.Cuesta.Ehrlich
