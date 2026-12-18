import SurrealAnalysis.NormalForms.P2Summable

/-!
Preservation of arbitrary summable families by a strongly linear function.
The test number with all coefficients equal to one on the union of the
supports controls both the support order and the finitely many indices at
each output scale. This step is needed even in the presence of cancellation.
-/
noncomputable section
universe u v
namespace Dissertation.Phase2.Summation
open Dissertation.B045 Dissertation.B047 Dissertation.Phase2.Cuesta
open Scale (coeff active)
open scoped Classical

/-- This all-scale notation pads the small support with zero terms.
No additivity or interchange of infinite sums is assumed here. -/
def weighted (F : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (e : Scale.{u}) :=
  real (coeff x e) * F e.val

def StrongLinear (F : Surreal.{u} → Surreal.{u}) :=
  ∀ x, Summable (weighted F x) ∧ IsSum (weighted F x) (F x)

variable {F : Surreal.{u} → Surreal.{u}} {I : Type v} {x : I → Surreal.{u}} {d : Scale.{u}}

theorem weighted_coeff (F : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (e d : Scale.{u}) :
    coeff (weighted F x e) d = coeff x e * coeff (F e.val) d :=
  scalar_coeff _ _ _

theorem padding_small (F : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) :
    Small.{u} (Function.support (weighted F x)) := by
  haveI := Scale.small_support x
  apply small_subset (s := active x)
  intro e h
  apply (e.nonzero_iff).mp
  intro eq
  exact h (by rw [weighted,eq,map_zero,zero_mul])

theorem envelope [Small.{u} I] (h : Summable x) : ∃ z, active z = unionSupport x := by
  let c : Scale.{u} → ℝ := fun e => if e ∈ unionSupport x then 1 else 0
  have k : Function.support c = unionSupport x := by
    ext e
    by_cases a : e ∈ unionSupport x <;> simp [Function.mem_support,c,a]
  haveI : Small.{u} (Function.support c) := k.symm ▸ small_union x
  obtain ⟨z,hz,_⟩ := realize c (by rw [k]; exact h.ordered)
  refine ⟨z,?_⟩
  rw [← k,← hz]
  exact Set.ext fun e => (e.nonzero_iff).symm

theorem live {z : Surreal.{u}} (env : active z = unionSupport x)
    {y : Surreal.{u}} (sub : active y ⊆ unionSupport x)
    {e : Scale.{u}} (h : coeff (weighted F y e) d ≠ 0) :
    coeff (weighted F z e) d ≠ 0 := by
  rw [weighted_coeff] at h ⊢
  refine mul_ne_zero ((e.nonzero_iff).mpr ?_) (right_ne_zero_of_mul h)
  rw [env]
  exact sub ((e.nonzero_iff).mp (left_ne_zero_of_mul h))

theorem input_sub (x : I → Surreal.{u}) (i : I) : active (x i) ⊆ unionSupport x :=
  Set.subset_iUnion (fun j => active (x j)) i

theorem image_summable [Small.{u} I] (hf : StrongLinear F) (h : Summable x) :
    Summable (fun i => F (x i)) := by
  obtain ⟨z,env⟩ := envelope h
  have witness (d : Scale.{u}) (i : I) (ne : coeff (F (x i)) d ≠ 0) :
      ∃ e, coeff (weighted F (x i) e) d ≠ 0 :=
    mem_union.mp ((hf (x i)).2.1 ((d.nonzero_iff).mp ne))
  constructor
  · apply (hf z).1.ordered.mono le_rfl
    intro e he
    obtain ⟨i,ne⟩ := mem_union.mp he
    obtain ⟨b,hb⟩ := witness _ _ ne
    exact mem_union.mpr ⟨b,live env (input_sub x i) hb⟩
  · intro d
    apply (((hf z).1.finite d).biUnion (t := fun e => Function.support
      (fun i => coeff (x i) e)) (fun e _ => h.finite e)).subset
    intro i hi
    obtain ⟨e,ne⟩ := witness d i hi
    refine Set.mem_biUnion (live env (input_sub x i) ne) ?_
    rw [weighted_coeff] at ne
    exact left_ne_zero_of_mul ne

theorem expansion (hf : StrongLinear F) {z y : Surreal.{u}}
    (sub : active y ⊆ active z) (d : Scale.{u}) :
    coeff (F y) d =
      ∑ e ∈ ((hf z).1.finite d).toFinset, coeff y e * coeff (F e.val) d := by
  rw [(hf y).2.2,sumCoeff]
  have h : Function.support (fun e => coeff (weighted F y e) d) ⊆
      ↑((hf z).1.finite d).toFinset := by
    intro e ne
    apply (Set.Finite.mem_toFinset _).mpr
    change coeff (weighted F z e) d ≠ 0
    change coeff (weighted F y e) d ≠ 0 at ne
    rw [weighted_coeff] at ne ⊢
    exact mul_ne_zero ((e.nonzero_iff).mpr (sub ((e.nonzero_iff).mp
      (left_ne_zero_of_mul ne)))) (right_ne_zero_of_mul ne)
  rw [finsum_eq_sum_of_support_subset _ h]
  exact Finset.sum_congr rfl fun _ _ => weighted_coeff _ _ _ _

theorem interchange [Small.{u} I] (hf : StrongLinear F) (h : Summable x)
    {y : Surreal.{u}} (hy : IsSum x y) : IsSum (fun i => F (x i)) (F y) := by
  obtain ⟨z,env⟩ := envelope h
  apply isSum_iff.mpr
  funext d
  let E := ((hf z).1.finite d).toFinset
  let A := E.biUnion fun e => (h.finite e).toFinset
  have bound (e : Scale.{u}) (he : e ∈ E) :
      Function.support (fun i => coeff (x i) e) ⊆ ↑A :=
    fun _ hi => Finset.mem_biUnion.mpr ⟨e,he,(Set.Finite.mem_toFinset _).mpr hi⟩
  have term (i : I) :
      coeff (F (x i)) d = ∑ e ∈ E, coeff (x i) e * coeff (F e.val) d :=
    expansion hf (by rw [env]; exact input_sub x i) d
  have all : Function.support (fun i => coeff (F (x i)) d) ⊆ ↑A := by
    intro i hi
    by_contra bad
    apply hi
    change coeff (F (x i)) d = 0
    rw [term i]
    apply Finset.sum_eq_zero
    intro e he
    have t : coeff (x i) e = 0 := not_ne_iff.mp (fun ne => bad (bound e he ne))
    rw [t,zero_mul]
  rw [expansion hf (z := z) (by rw [env];exact hy.1) d, sumCoeff,
    finsum_eq_sum_of_support_subset _ all]
  simp_rw [term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [hy.2,sumCoeff,finsum_eq_sum_of_support_subset _ (bound e he),Finset.sum_mul]

theorem strong_linearity [Small.{u} I] (hf : StrongLinear F) (h : Summable x) :
    ∃ k : Summable (fun i => F (x i)), F (total h) = total k := by
  let k := image_summable hf h
  exact ⟨k,Scale.coeff_injective ((interchange hf h (total_spec h)).2.trans (total_spec k).2.symm)⟩

end Dissertation.Phase2.Summation
