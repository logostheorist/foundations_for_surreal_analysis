import SurrealAnalysis.Hulls.P2WitnessHull

/-! The alternative construction in Proposition O. Each step adds the
specified function values, all shorter segmentes, field operations with
legal inverses, and every root of every nonzero polynomial over the
previous stage. No appeal to closedness of an infinite-arity rule. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Hull
open Dissertation.SurdReview Dissertation.B060 Polynomial
open scoped Dissertation.Phase2.Cuesta

inductive Rules (G : Operations.{u}) (D : Set Surreal.{u}) : Surreal.{u} → Prop where
  | retain {x} : x ∈ D → Rules G D x
  | zero : Rules G D 0
  | one : Rules G D 1
  | neg {x} : x ∈ D → Rules G D (-x)
  | add {x y} : x ∈ D → y ∈ D → Rules G D (x+y)
  | mul {x y} : x ∈ D → y ∈ D → Rules G D (x*y)
  | inv {x} : x ∈ D → x ≠ 0 → Rules G D x⁻¹
  | segment {x y} : x ∈ D → Prior y x → Rules G D y
  | app (i) (x) : (∀ j, x j ∈ D) → Rules G D (G.eval i x)
  | root (p : Polynomial Surreal) (x) : p ≠ 0 → Over D p → p.eval x = 0 → Rules G D x

def stage (G : Operations.{u}) (X : Set Surreal.{u}) : ℕ → Set Surreal.{u}
  | 0 => X
  | n+1 => {x | Rules G (stage G X n) x}

def union (G : Operations.{u}) (X : Set Surreal.{u}) := ⋃ n, stage G X n

variable {A : Subfield Surreal.{u}} {G : Operations.{u}} {X : Set Surreal.{u}}

theorem stage_mono (G : Operations.{u}) (X : Set Surreal.{u}) : Monotone (stage G X) :=
  monotone_nat_of_le_succ fun _ _ h => .retain h

theorem stage_le (a : Admissible G A) (h : X ⊆ (A : Set Surreal)) (n : ℕ) :
    stage G X n ⊆ (A : Set Surreal) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    change Rules G (stage G X n) x at hx
    cases hx with
    | retain x => exact ih x
    | zero => exact A.zero_mem
    | one => exact A.one_mem
    | neg x => exact A.neg_mem (ih x)
    | add x y => exact A.add_mem (ih x) (ih y)
    | mul x y => exact A.mul_mem (ih x) (ih y)
    | inv x _ => exact A.inv_mem (ih x)
    | segment x p => exact a.2.1 p (ih x)
    | app i x c => exact a.2.2 i x (fun j => ih (c j))
    | root p x nz c e => exact ambient_root a.1 nz (fun j h => ih (c j h)) e

theorem included (G : Operations.{u}) (X : Set Surreal.{u}) : X ⊆ union G X :=
  Set.subset_iUnion (stage G X) 0

theorem union_le (a : Admissible G A) (h : X ⊆ (A : Set Surreal)) :
    union G X ⊆ (A : Set Surreal) := Set.iUnion_subset (stage_le a h)

theorem finite_stage {I : Type*} (s : Finset I) (f : I → Surreal.{u})
    (h : ∀ i ∈ s, f i ∈ union G X) : ∃ n, ∀ i ∈ s, f i ∈ stage G X n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨n,q⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨m,r⟩ := Set.mem_iUnion.mp (h i (Finset.mem_insert_self _ _))
    refine ⟨max m n,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|k
    · exact stage_mono G X (le_max_left _ _) r
    exact stage_mono G X (le_max_right _ _) (q j k)

theorem stable {x} (h : Rules G (union G X) x) : x ∈ union G X := by
  have insert {x n} (p : Rules G (stage G X n) x) : x ∈ union G X :=
    Set.mem_iUnion.mpr ⟨n+1,p⟩
  cases h with
  | retain x => exact x
  | zero => exact insert (n := 0) .zero
  | one => exact insert (n := 0) .one
  | neg x =>
    obtain ⟨n,p⟩ := Set.mem_iUnion.mp x
    exact insert (.neg p)
  | add x y =>
    obtain ⟨n,p⟩ := Set.mem_iUnion.mp x
    obtain ⟨m,q⟩ := Set.mem_iUnion.mp y
    exact insert (n := max n m) (.add (stage_mono G X (le_max_left _ _) p)
      (stage_mono G X (le_max_right _ _) q))
  | mul x y =>
    obtain ⟨n,p⟩ := Set.mem_iUnion.mp x
    obtain ⟨m,q⟩ := Set.mem_iUnion.mp y
    exact insert (n := max n m) (.mul (stage_mono G X (le_max_left _ _) p)
      (stage_mono G X (le_max_right _ _) q))
  | inv x nz =>
    obtain ⟨n,p⟩ := Set.mem_iUnion.mp x
    exact insert (.inv p nz)
  | segment x r =>
    obtain ⟨n,p⟩ := Set.mem_iUnion.mp x
    exact insert (.segment p r)
  | app i x c =>
    obtain ⟨n,p⟩ := finite_stage Finset.univ x (fun j _ => c j)
    exact insert (n := n) (.app i x fun j => p j (Finset.mem_univ _))
  | root p x nz c e =>
    obtain ⟨n,t⟩ := finite_stage p.support p.coeff c
    exact insert (n := n) (.root p x nz t e)

def field (G : Operations.{u}) (X : Set Surreal.{u}) : Subfield Surreal.{u} where
  carrier := union G X
  zero_mem' := stable .zero
  one_mem' := stable .one
  neg_mem' := fun h => stable (.neg h)
  add_mem' := fun h k => stable (.add h k)
  mul_mem' := fun h k => stable (.mul h k)
  inv_mem' := by
    intro x h
    by_cases e : x = 0
    · rw [e,inv_zero]; exact stable .zero
    exact stable (.inv h e)

theorem initial (G : Operations.{u}) (X : Set Surreal.{u}) : Initial (field G X) :=
  fun _ _ p h => stable (.segment h p)

theorem preserved (G : Operations.{u}) (X : Set Surreal.{u}) : Preserved G (field G X) :=
  fun i x h => stable (.app i x h)

theorem roots {p : Polynomial Surreal.{u}} (nz : p ≠ 0) (c : Over (field G X : Set Surreal) p)
    {y : Surreal.{u}} (e : p.eval y = 0) : y ∈ field G X := stable (.root p y nz c e)

end Dissertation.Phase2.Witness.Hull
