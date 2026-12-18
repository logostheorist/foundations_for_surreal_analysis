import SurrealAnalysis.Hulls.P2WitnessStages
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Algebraic

/-! If a nonzero polynomial over A has a monic factor over K, the
factor's coefficients are algebraic over A. Work in a splitting
field of the factor. Its roots are algebraic, so its coefficients
lie in the integral closure. Descent uses injectivity. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Hull
open Polynomial
variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
  {p : F[X]} {q : K[X]}

theorem factor_algebraic (nz : p ≠ 0) (m : q.Monic)
    (d : q ∣ p.map (algebraMap F K)) (n : ℕ) :
    IsAlgebraic F (q.coeff n) := by
  let E := q.SplittingField
  let i := algebraMap K E
  let R := integralClosure F E
  have h (x) (a : x ∈ (q.map i).roots) : IsAlgebraic F x := by
    refine ⟨p,nz,?_⟩
    have e := (mem_roots (m.map i).ne_zero).mp a
    have w : q.map i ∣ p.map (algebraMap F E) := by
      rw [IsScalarTower.algebraMap_eq F K E,← map_map]
      exact map_dvd i d
    rw [aeval_def,← eval_map]
    obtain ⟨r,c⟩ := w
    rw [c,eval_mul,show eval x (q.map i) = 0 from e,zero_mul]
  have r (x) (a : x ∈ (q.map i).roots) : x ∈ (algebraMap R E).range :=
    ⟨⟨x,(mem_integralClosure_iff F E).mpr (h _ a).isIntegral⟩,rfl⟩
  have s := (splits_id_iff_splits i).mpr (SplittingField.splits q)
  have l := mem_lift_of_splits_of_roots_mem_range R s (m.map i) r
  obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp l n
  rw [coeff_map] at hx
  apply (isAlgebraic_algebraMap_iff (algebraMap K E).injective).mp
  change IsAlgebraic F (i _)
  rw [← hx]
  exact isAlgebraic_iff_isIntegral.mpr ((mem_integralClosure_iff F E).mp x.property)

section Ordered
variable {L : Type w} [LinearOrderedField L] {A : Subfield L}

def RootClosed (A : Subfield L) :=
  ∀ p : L[X], p ≠ 0 → Over (A : Set L) p → ∀ x, p.eval x = 0 → x ∈ A

theorem over_iff {q : L[X]} :
    Over (A : Set L) q ↔ q ∈ lifts (algebraMap A L) := by
  rw [lifts_iff_coeff_lifts]
  exact ⟨fun h n => ⟨⟨_,all_coeff A h n⟩,rfl⟩,fun h n _ => by
    obtain ⟨x,e⟩ := h n
    exact e ▸ x.property⟩

theorem RootClosed.contains (h : RootClosed A) {x : L} (a : IsAlgebraic A x) : x ∈ A := by
  obtain ⟨p,nz,w⟩ := a
  refine h (p.map (algebraMap A L)) (map_ne_zero nz) ?_ _ ?_
  · exact over_iff.mpr ((mem_lifts _).mpr ⟨_,rfl⟩)
  · rwa [eval_map,← aeval_def]

theorem RootClosed.monic_factor (h : RootClosed A) {p f : L[X]} (nz : p ≠ 0)
    (c : Over (A : Set L) p) (m : f.Monic) (d : f ∣ p) : Over (A : Set L) f := by
  obtain ⟨q,rfl⟩ := (mem_lifts _).mp (over_iff.mp c)
  have a : q ≠ 0 := by rintro rfl; exact nz (by simp)
  exact fun n _ => h.contains (factor_algebraic a m d n)

end Ordered
end Dissertation.Phase2.Witness.Hull
