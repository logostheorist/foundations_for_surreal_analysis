import SurrealAnalysis.NormalForms.P2HahnCuts
import SurrealAnalysis.Pairs.Convolution

/-! Summable set-indexed families in §2.3. Support predicates are on the
canonical representatives of the positive Archimedean classes. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Summation
open Dissertation.B045 Dissertation.B047 Dissertation.Phase2.NormalForm
open Dissertation.Phase2.Cuesta
open Ordinal
open Scale (coeff active)
open scoped Classical

theorem wellOrderOn {A : Set Scale.{u}} (h : A.WellFoundedOn earlier) :
    IsWellOrder A (fun e f => earlier e.val f.val) where
  trichotomous a b := by
    rcases lt_trichotomy b.val.val a.val.val with l|e|l
    · exact Or.inl l
    · exact Or.inr (Or.inl (Subtype.ext (Scale.ext_val e.symm)))
    · exact Or.inr (Or.inr l)
  trans _ _ _ p q := lt_trans q p
  wf := h

/-- Reindex a small reverse well ordered set by an ordinal in the same
universe as birthdays. All enumeration and coefficient assertions transport. -/
theorem realize (c : Scale.{u} → ℝ) [Small.{u} (Function.support c)]
    (h : (Function.support c).WellFoundedOn earlier) :
    ∃! x, coeff x = c := by
  let A := Function.support c
  let r (a b : A) := earlier a.val b.val
  haveI : IsWellOrder A r := wellOrderOn h
  let iso := RelIso.preimage (equivShrink.{u} A).symm r
  let t := (equivShrink.{u} A).symm ⁻¹'o r
  haveI : IsWellOrder _ t := iso.toRelEmbedding.isWellOrder
  let f := (Ordinal.enum t).trans iso
  let s : Series.{u} := {
    size := Ordinal.type t
    exponent := fun i => power (f i).val
    scalar := fun i => c (f i).val
    decreasing := fun i j l => power_lt.mpr (f.map_rel_iff.mpr l)
    nonzero := fun i => (f i).property }
  have a : coeff s.total = c := by
    funext e
    by_cases p : c e ≠ 0
    · obtain ⟨i,hi⟩ := f.surjective ⟨e,p⟩
      apply ((s.represents_total e _).mpr _).1
      refine ⟨i,?_⟩
      change power (f i).val = power e ∧ c (f i).val = c e
      rw [hi]
      exact ⟨rfl,rfl⟩
    · rw [not_ne_iff.mp p]
      by_contra ne
      obtain ⟨i,b,_⟩ := (s.represents_total e _).mp ⟨rfl,ne⟩
      have k : (f i).val = e := Scale.ext_val
        ((Dissertation.SurdReview.scale_value _).symm.trans
         ((congrArg Dissertation.SurdReview.omegaMap b).trans (Dissertation.SurdReview.scale_value _)))
      exact p (k ▸ (show c (f i).val ≠ 0 from (f i).property))
  exact ⟨_,a,fun _ e => Scale.coeff_injective (e.trans a.symm)⟩

/-- Multiplication by the embedded real acts on every coefficient.
The convolution fiber is contained in the single pair (1,d). -/
theorem scalar_coeff (r : ℝ) (x : Surreal.{u}) (d : Scale.{u}) :
    coeff (real r * x) d = r * coeff x d := by
  rw [convolution,Finset.sum_eq_single (unitScale,d)]
  · rw [real_coeff,unit_val,if_pos rfl]
  · intro p hp ne
    obtain ⟨a,_,h⟩ := (Set.Finite.mem_toFinset _).mp hp
    have b : p.1 = unitScale := pure_active a |>.symm
    rw [b,unit_val,one_mul] at h
    exact (ne (Prod.ext b (Scale.ext_val h))).elim
  · intro h
    change coeff (real r) unitScale * coeff x d = 0
    rw [real_coeff,unit_val,if_pos rfl]
    by_cases p : r = 0
    · rw [p,zero_mul]
    by_cases q : coeff x d = 0
    · rw [q,mul_zero]
    refine (h ((Set.Finite.mem_toFinset _).mpr ⟨?_,(d.nonzero_iff).mp q,?_⟩)).elim
    · apply (Scale.nonzero_iff _).mp
      rw [real_coeff,unit_val,if_pos rfl]
      exact p
    · exact (show unitScale.val * d.val = d.val by rw [unit_val,one_mul])

variable {I : Type v}

def unionSupport (x : I → Surreal.{u}) := ⋃ i, active (x i)

theorem mem_union {x : I → Surreal.{u}} {e : Scale.{u}} :
    e ∈ unionSupport x ↔ ∃ i, coeff (x i) e ≠ 0 := by
  simp only [unionSupport,Set.mem_iUnion,Scale.nonzero_iff]

structure Summable (x : I → Surreal.{u}) : Prop where
  ordered : (unionSupport x).WellFoundedOn earlier
  finite : ∀ e, (Function.support fun i => coeff (x i) e).Finite

def sumCoeff (x : I → Surreal.{u}) (e : Scale.{u}) := ∑ᶠ i, coeff (x i) e

def IsSum (x : I → Surreal.{u}) (y : Surreal.{u}) :=
  active y ⊆ unionSupport x ∧ coeff y = sumCoeff x

theorem supp_sum (x : I → Surreal.{u}) : Function.support (sumCoeff x) ⊆ unionSupport x := by
  intro e ne
  rw [mem_union]
  by_contra! h
  exact ne (finsum_eq_zero_of_forall_eq_zero h)

theorem small_union (x : I → Surreal.{u}) [Small.{u} I] : Small.{u} (unionSupport x) := by
  haveI : ∀ i, Small.{u} (active (x i)) := fun _ => Scale.small_support _
  exact small_iUnion _

theorem isSum_iff {x : I → Surreal.{u}} {y : Surreal.{u}} :
    IsSum x y ↔ coeff y = sumCoeff x := by
  refine ⟨And.right,fun h => ⟨fun e he => supp_sum x ?_,h⟩⟩
  rw [← h]
  exact (e.nonzero_iff).mpr he

theorem sum_unique {x : I → Surreal.{u}} [Small.{u} I] (h : Summable x) :
    ∃! y, IsSum x y := by
  haveI := small_union x
  haveI := small_subset (supp_sum x)
  simp_rw [isSum_iff]
  exact realize _ (h.ordered.mono le_rfl (supp_sum x))

def total {x : I → Surreal.{u}} [Small.{u} I] (h : Summable x) : Surreal.{u} :=
  (sum_unique h).choose

theorem total_spec {x : I → Surreal.{u}} [Small.{u} I] (h : Summable x) :
    IsSum x (total h) := (sum_unique h).choose_spec.1

end Dissertation.Phase2.Summation
