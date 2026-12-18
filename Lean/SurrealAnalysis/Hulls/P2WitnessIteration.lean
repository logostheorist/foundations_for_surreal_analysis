import SurrealAnalysis.Hulls.P2WitnessAlgebraic
import SurrealAnalysis.Hulls.P2WitnessRational

/-! Equivalence of the two hull constructions. All monic factors of
a polynomial over the union descend from the real closed ambient
field, since their coefficients are algebraic over the union. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Hull
open Polynomial
open scoped Dissertation.Phase2.Cuesta

section Ordered
variable {K : Type u} [LinearOrderedField K] {A B : Subfield K}

theorem descend {p : K[X]} (s : SplitsOver B p) (c : p.leadingCoeff ∈ A)
    (h : ∀ q : K[X], q.Monic → q ∣ p → Over (A : Set K) q) :
    SplitsOver A p := by
  induction s with
  | scalar x _ =>
    rw [leadingCoeff_C] at c
    exact .scalar x c
  | @add p f _ k _ ih =>
    rw [leadingCoeff_mul,k.monic,mul_one] at c
    exact .add (ih c (fun q m d => h q m (d.trans (dvd_mul_right _ _))))
      k (h f k.monic (dvd_mul_left _ _))

theorem inherited (h : A ≤ B) (a : RealClosed B) :
    RootClosed A ↔ RealClosed A := by
  constructor
  · intro v p c
    by_cases z : p = 0
    · rw [z,← map_zero C]
      exact .scalar 0 (Subfield.zero_mem _)
    exact descend (a p (fun i u => h (c i u))) (all_coeff A c p.natDegree)
      (fun _ m d => v.monic_factor z c m d)
  · exact fun r p nz c _ h => (r p c).root nz h

end Ordered

variable {A : Subfield Surreal.{u}} {G : Operations.{u}} {X : Set Surreal.{u}}

theorem iterated_admissible (a : Admissible G A) (x : X ⊆ (A : Set Surreal)) :
    Admissible G (field G X) :=
  ⟨(inherited (show field G X ≤ A from union_le a x) a.1).mp
    (fun _ nz c _ h => roots nz c h),initial G X,preserved G X⟩

theorem iterated_eq (a : Admissible G A) (x : X ⊆ (A : Set Surreal)) :
    field G X = hull G A X := by
  have l := least a x
  exact le_antisymm (show field G X ≤ hull G A X from union_le l.1.2.2 l.1.2.1)
    (l.2 ⟨union_le a x,included _ _,iterated_admissible a x⟩)

theorem union_eq (a : Admissible G A) (x : X ⊆ (A : Set Surreal)) :
    (⋃ n, stage G X n) = (hull G A X : Set Surreal) := by
  rw [← iterated_eq a x]
  rfl

end Dissertation.Phase2.Witness.Hull
