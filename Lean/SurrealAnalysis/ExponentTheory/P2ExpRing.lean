import SurrealAnalysis.Exponential.P2ExpExistence
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Addendum 8. The four generator families as printed do not depend
on s. The coefficient field supplies all constant functions. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.ExpRing
open Dissertation.SurdReview Compounds Compounds.Syntax
open scoped Dissertation.Phase2.Cuesta
open Compounds.Exponential
variable {n : ℕ}
abbrev Fn (n : ℕ) := Inputs.{u} n → Surreal.{u}
def invQuad (x : Surreal.{u}) := (1+x^2)⁻¹

def gen (n : ℕ) (j : Fin 4 × Fin n) : Fn.{u} n :=
  ![(fun x => x j.2),(fun x => invQuad (x j.2)),
    (fun x => candidate (invQuad (x j.2))),(fun x => candidate (x j.2))] j.1

def family (K : Subfield Surreal.{u}) (n : ℕ) :=
  Algebra.adjoin K (Set.range (gen.{u} n))

theorem noetherian (K : Subfield Surreal.{u}) (n : ℕ) :
    IsNoetherianRing (family K n) :=
  isNoetherianRing_of_fg (R := K) (Subalgebra.fg_def.mpr
    ⟨_,Set.finite_range (gen n),rfl⟩)

theorem generated (inv : Generated (liftOne invQuad.{u})) (K : Subfield Surreal.{u})
    {f : Fn n} (h : f ∈ family K n) : Generated f := by
  refine Algebra.adjoin_induction (p := fun g _ => Generated g) ?_
    (fun r => Generated.literal r.val) (fun _ _ _ _ a b => a.add b)
    (fun _ _ _ _ a b => a.mul b) h
  rintro _ ⟨⟨j,i⟩,rfl⟩
  have a : Generated (fun x : Inputs.{u} n => invQuad (x i)) :=
    Generated.comp (a := fun _ => fun x => x i) inv (fun _ => .coord i)
  fin_cases j
  · exact .coord i
  · exact a
  · exact Generated.comp (a := fun _ => fun x => invQuad (x i))
      exponential.2.2.1 (fun _ => a)
  · exact Generated.comp (a := fun _ => fun x => x i) exponential.2.2.1 (fun _ => .coord i)

theorem differential (K : Subfield Surreal.{u}) (D : Fn n → Fn n)
    (constant : ∀ r : K, D (fun _ => r.val) = 0)
    (add : ∀ f g, D (f+g) = D f + D g)
    (prod : ∀ f g, D (f*g) = D f * g + f * D g)
    (coord : ∀ i : Fin n, D (fun x => x i) ∈ family K n)
    (inv : ∀ i, D (gen n (1,i)) = -(1+1) * gen n (0,i) * gen n (1,i)^2 * D (gen n (0,i)))
    (exp : ∀ i, D (gen n (2,i)) = gen n (2,i) * D (gen n (1,i)))
    (full : ∀ i, D (gen n (3,i)) = gen n (3,i) * D (gen n (0,i)))
    {f : Fn n} (h : f ∈ family K n) : D f ∈ family K n := by
  have m (j) (i) : gen n (j,i) ∈ family K n := Algebra.subset_adjoin (Set.mem_range_self _)
  have r (i) : D (gen n (1,i)) ∈ family K n := by
    rw [inv]
    exact mul_mem (mul_mem (mul_mem (neg_mem (add_mem (one_mem _) (one_mem _))) (m _ _))
      (pow_mem (m _ _) _)) (coord i)
  refine Algebra.adjoin_induction (p := fun g _ => D g ∈ family K n) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨⟨j,i⟩,rfl⟩
    fin_cases j
    · exact coord i
    · exact r i
    · exact (exp i).symm ▸ mul_mem (m 2 i) (r i)
    · exact (full i).symm ▸ mul_mem (m 3 i) (coord i)
  · intro r
    exact (constant r).symm ▸ (zero_mem (family K n))
  · intro x y _ _ a b
    rw [add]
    exact add_mem a b
  · intro x y hx hy a b
    rw [prod]
    exact add_mem (mul_mem a hy) (mul_mem hx b)

theorem jacobian (K : Subfield Surreal.{u}) (D : Fin n → Fn n → Fn n)
    (closed : ∀ j f, f ∈ family K n → D j f ∈ family K n)
    (f : Fin n → Fn n) (h : ∀ i, f i ∈ family K n) :
    (Matrix.of fun i j => D j (f i)).det ∈ family K n := by
  let R := family K n
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨_,closed j _ (h i)⟩
  have e := R.val.toRingHom.map_det A
  exact e ▸ A.det.property

end Dissertation.Phase2.Witness.ExpRing
