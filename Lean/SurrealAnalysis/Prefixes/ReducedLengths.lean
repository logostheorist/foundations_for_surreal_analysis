import SurrealAnalysis.Prefixes.TermLengths
import SurrealAnalysis.Translation.TranslationCells

/-! Exact sign accounting after collection. A common minus is tested
separately from the coefficient-dependent exceptional cancellation. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B045 Dissertation.B045.Scale Dissertation.B047
open Dissertation.B060 (length)
open scoped NaturalOps

def charge (x : Surreal.{u}) (e : Scale.{u}) :=
  length (e.strict.trunc x) - length (e.weak.trunc x)

theorem charge_exact (x : Surreal.{u}) (e : Scale.{u}) :
    length (e.weak.trunc x) + charge x e = length (e.strict.trunc x) :=
  Ordinal.add_sub_cancel_of_le (term_prefix e x).1

theorem charge_pos (x : Surreal.{u}) (e : Scale.{u}) :
    0 < charge x e ↔ e ∈ active x := by
  have h := charge_exact x e
  constructor
  · intro l
    exact active_iff.mpr (fun eq => (lt_add_of_pos_right (length (e.weak.trunc x)) l).ne
      ((congrArg length eq.symm).trans h.symm))
  · intro a
    apply lt_of_le_of_ne (Ordinal.zero_le _)
    intro eq
    rw [← eq,add_zero] at h
    exact (grows a).ne h

theorem charge_cover (x : Surreal.{u}) {i} (h : i < length x) :
    ∃! e : Scale.{u}, length (e.weak.trunc x) ≤ i ∧
      i < length (e.weak.trunc x) + charge x e := by
  simp only [charge_exact]
  exact coverage x h

theorem live_fiber (x y : Surreal.{u}) (e : Scale.{u}) :
    0 < charge (x*y) e ↔
      (∑ p ∈ (finite_fiber x y e).toFinset, coeff x p.1 * coeff y p.2) ≠ 0 := by
  rw [charge_pos,← Scale.nonzero_iff,convolution]

/-- B133 on a row of the multiplication table, before coefficient collection. -/
theorem row_failure {a b : Scale.{u}} (h : b.val < a.val) (c : Scale.{u}) :
    ¬SharedMinus (power (scaleProduct b c)) (power (scaleProduct a c)) ↔
      ∃ d : Ordinal.{u}, toSurreal d - power a ≤ power c ∧
        power c ≤ toSurreal d - power b := by
  rw [power_add,power_add]
  exact translated_failure (power_lt.mpr h) _

/-- Even after deleting arbitrary entries, late terms in a strictly
decreasing sequence share a first minus. This concerns the original
exponents. It says nothing about later minuses or run lengths. -/
theorem eventual_shared (v : ℕ → Surreal.{u}) (h : StrictAnti v) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ j > i, SharedMinus (v j) (v i) := by
  obtain ⟨n,hn⟩ := csInf_mem (Set.range_nonempty (B049.alpha ∘ v))
  have le (j : ℕ) : B049.alpha (v n) ≤ B049.alpha (v j) :=
    hn.trans_le (csInf_le' (s := Set.range (B049.alpha ∘ v)) ⟨j,rfl⟩)
  refine ⟨n+1,fun i hi j hj => (shared_cell (h hj)).mpr ?_⟩
  rintro ⟨d,l,r⟩
  exact (h (show n < i from hi)).not_le ((B049.major _).trans
    ((toSurreal.monotone ((le j).trans (B049.least l))).trans r))

theorem row_tail (v : ℕ → Scale.{u}) (h : StrictAnti (fun i => (v i).val)) (c : Scale.{u}) :
    ∃ n : ℕ, ∀ i ≥ n, ∀ j > i,
      SharedMinus (power (scaleProduct (v j) c)) (power (scaleProduct (v i) c)) := by
  apply eventual_shared
  intro i j lt
  dsimp only
  rw [power_add,power_add]
  exact add_lt_add_right (power_lt.mpr (h lt)) _

/-- A missing earlier witness to deletion I must have a zero full fiber
sum. The converse need not hold because another witness may survive. -/
theorem lost_witness {x y : Surreal.{u}} {e d : Scale.{u}} {i : Ordinal.{u}}
    (keep : keepSign (x*y) e i) (sg : e.exponent.sym i = 0)
    (lt : e.val < d.val) (share : e.exponent.Through d.exponent i) :
    (∑ p ∈ (finite_fiber x y d).toFinset, coeff x p.1 * coeff y p.2) = 0 := by
  by_contra ne
  exact (keep sg).1 ⟨d,⟨(charge_pos _ _).mp ((live_fiber _ _ _).mpr ne),lt⟩,share⟩

/-- A sufficient condition on sign positions, stronger than assigning
just one pair per output term. -/
theorem sign_grid (x y : Surreal.{u})
    (h : B047.grid (length x) (length y) (length (x*y))) :
    length (x*y) ≤ length x ⨳ length y := product_bound _ _ _ h

end Dissertation.SurdReview
