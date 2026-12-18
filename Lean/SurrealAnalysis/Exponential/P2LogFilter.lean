import SurrealAnalysis.Exponential.P2ExpReal

/-! Comparison only. The two exclusion tests in Rubinstein-Salzedo and
Swaminathan, arXiv:1307.7392v3, p. 9, read with the printed disjunction.
This is about nlog, not the arctangent or Gonshor's logarithm. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.LogFilter
open Dissertation.B025 Dissertation.SurdReview Cuesta Arithmetic Signs
open scoped Dissertation.Phase2.Cuesta

def keep (x y : Surreal.{u}) :=
  |(x-y)/(1-y)| < 1 ∧ |(x-y)/(1-x)| < 1

def filter (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{y ∈ A.L | keep x y},{y ∈ A.R | keep x y}⟩

theorem minus_one : Presents ⟨∅,{0}⟩ (-1 : Surreal.{u}) := by
  simpa [opposite] using neg_uniform first_positive.{u}

theorem excluded : ¬ keep (-1 : Surreal.{u}) 0 := by
  simp [keep]

theorem erased : filter (-1 : Surreal.{u}) ⟨∅,{0}⟩ = ⟨∅,∅⟩ := by
  simp [filter,excluded,Set.ext_iff]

theorem empty_value {x : Surreal.{u}} (p : Presents ⟨∅,∅⟩ x) : x = 0 := by
  have k : Between ⟨∅,∅⟩ (0 : Surreal.{u}) :=
    ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩
  exact extends_antisymm (simplest p k) (zero_prefix _)

theorem no_preservation :
    ¬ Presents (filter (-1 : Surreal.{u}) ⟨∅,{0}⟩) (-1) := by
  rw [erased]
  exact fun p => neg_ne_zero.mpr one_ne_zero (empty_value p)

/-- All four families use an option. The output thus has no term if the
filtered input has neither side, regardless of the Taylor coefficients. -/
theorem no_real_agreement (B : Sides.{u})
    (used : ∀ z ∈ B.L ∪ B.R, ∃ y ∈ ({0} : Set Surreal.{u}), keep (-1) y)
    (p : Presents B (-real (Real.log 2))) : False := by
  have no (z) (h : z ∈ B.L ∪ B.R) : False := by
    obtain ⟨y,k,g⟩ := used z h
    rw [Set.mem_singleton_iff.mp k] at g
    exact excluded g
  have e : B = ⟨∅,∅⟩ := by
    have l : B.L = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun z h => no z (.inl h))
    have r : B.R = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun z h => no z (.inr h))
    exact congrArg₂ Sides.mk l r
  rw [e] at p
  exact (neg_ne_zero.mpr (Exponential.real_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))).ne')
    (empty_value p)

end Dissertation.Phase2.Compounds.LogFilter
