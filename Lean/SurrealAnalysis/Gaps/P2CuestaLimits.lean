import SurrealAnalysis.Gaps.P2CuestaExamples

/-! §2.4.2. The proposed sequence operator uses strict comparison with the
supremum and infimum in the analytic completion. These comparisons are
expressed by strict witnesses. This definition and order convergence are
kept distinct, with a compatibility result at numerical order limits. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length le_length)
open Dissertation.B025 Dissertation.SurdReview
open Ordinal (toSurreal)

def Numerical {I : Type v} [Preorder I] (f : I → Surreal.{u}) (a : Surreal.{u}) :=
  ∀ ε > 0, ∃ i, ∀ j ≥ i, |f j - a| < ε

/-- A set-size family of positive tolerances has a positive lower bound. -/
theorem small_lower (S : Set Surreal.{u}) [Small.{u} S] (pos : ∀ x ∈ S, 0 < x) :
    ∃ ε > 0, ∀ x ∈ S, ε < x := by
  let A : Sides.{u} := ⟨{0},S⟩
  have s : Separated A := by
    rintro _ rfl t h
    exact pos t h
  letI : Small.{u} A.L := inferInstanceAs (Small.{u} ({0} : Set Surreal.{u}))
  letI : Small.{u} A.R := inferInstanceAs (Small.{u} S)
  obtain ⟨ε,p,_⟩ := small_value s
  exact ⟨ε,p.1.1 _ rfl,p.1.2⟩

theorem eventually_equal {I : Type v} [Preorder I] [Small.{u} I]
    {f : I → Surreal.{u}} {a : Surreal.{u}} (h : Numerical f a) :
    ∃ i, ∀ j ≥ i, f j = a := by
  let s := {i | f i ≠ a}
  let S := (fun i => |f i - a|) '' s
  letI : Small.{u} S := small_image _ _
  have pos : ∀ x ∈ S, 0 < x := by
    rintro _ ⟨i,hi,rfl⟩
    exact abs_pos.mpr (sub_ne_zero.mpr hi)
  obtain ⟨ε,p,q⟩ := small_lower S pos
  obtain ⟨i,hi⟩ := h ε p
  exact ⟨i,fun j hj => Classical.byContradiction fun ne =>
    (hi j hj).not_le (q _ ⟨j,ne,rfl⟩).le⟩

def Cauchy (f : Ordinal.{u} → Surreal.{u}) :=
  ∀ ε > 0, ∃ i, ∀ j ≥ i, ∀ k ≥ i, |f j - f k| < ε

def tails (f : Ordinal.{u} → Surreal.{u}) : Sides.{u} :=
  ⟨{p | ∃ q, p < q ∧ ∃ i, ∀ j ≥ i, q < f j},
   {p | ∃ q, q < p ∧ ∃ i, ∀ j ≥ i, f j < q}⟩

theorem tails_sep (f : Ordinal.{u} → Surreal.{u}) : Separated (tails f) := by
  rintro _ ⟨q,pq,i,l⟩ _ ⟨r,rs,j,h⟩
  exact ((pq.trans (l _ (le_max_left i j))).trans (h _ (le_max_right i j))).trans rs

def proposed (f : Ordinal.{u} → Surreal.{u}) :=
  analytic (dedekind (tails f) (tails_sep f))

variable {f : Ordinal.{u} → Surreal.{u}} {a : Surreal.{u}}

theorem numerical_order (h : Numerical f a) : OrderLimit f a := by
  constructor
  · intro t l
    obtain ⟨i,k⟩ := h (a-t) (sub_pos.mpr l)
    exact ⟨i, fun j hj => by linarith only [(abs_lt.mp (k j hj)).1]⟩
  · intro t l
    obtain ⟨i,k⟩ := h (t-a) (sub_pos.mpr l)
    exact ⟨i, fun j hj => by linarith only [(abs_lt.mp (k j hj)).2]⟩

theorem numerical_cauchy (h : Numerical f a) : Cauchy f := by
  intro ε he
  obtain ⟨i,k⟩ := h (ε/2) (half_pos he)
  refine ⟨i,fun j hj l hl => (abs_sub_le _ a _).trans_lt ?_⟩
  rw [abs_sub_comm a]
  exact (add_lt_add (k j hj) (k l hl)).trans_eq (add_halves _)

theorem tails_strict (h : OrderLimit f a) : tails f = strict a := by
  apply sides_ext
  · intro t
    constructor
    · rintro ⟨q,l,i,k⟩
      exact l.trans_le (le_of_not_gt fun e => by
        obtain ⟨j,hj⟩ := h.2 q e
        exact (k _ (le_max_left i j)).not_le (hj _ (le_max_right i j)).le)
    · intro l
      obtain ⟨q,p,k⟩ := dense (show t < a from l)
      exact ⟨q,p,h.1 q k⟩
  · intro t
    constructor
    · rintro ⟨q,l,i,k⟩
      exact lt_of_le_of_lt (le_of_not_gt fun e => by
        obtain ⟨j,hj⟩ := h.1 q e
        exact (k _ (le_max_left i j)).not_le (hj _ (le_max_right i j)).le) l
    · intro l
      obtain ⟨q,p,k⟩ := dense (show a < t from l)
      exact ⟨q,k,h.2 q p⟩

theorem proposed_at_limit (h : OrderLimit f a) : proposed f = .num a := by
  have p : Presents (tails f) a := by rw [tails_strict h]; exact strict_value _
  rw [proposed, dedekind_eq, (num_iff _).mpr p]
  rfl

def reciprocals (i : Ordinal.{u}) := 1 / (toSurreal i + 1)

theorem reciprocal_zero : Numerical reciprocals.{u} 0 := by
  intro ε he
  refine ⟨length (1/ε),fun j hj => ?_⟩
  have p := add_pos_of_nonneg_of_pos (ordinal_nonneg j) zero_lt_one
  rw [reciprocals, sub_zero, abs_of_pos (one_div_pos.mpr p), one_div_lt p he]
  exact ((le_length (1/ε)).trans (toSurreal.monotone hj)).trans_lt (lt_add_of_pos_right _ zero_lt_one)

theorem reciprocal_example :
    (∀ i, 0 < reciprocals.{u} i) ∧ Cauchy reciprocals.{u} ∧
      proposed reciprocals.{u} = .num 0 :=
  ⟨fun i => one_div_pos.mpr (add_pos_of_nonneg_of_pos (ordinal_nonneg i) zero_lt_one),
    numerical_cauchy reciprocal_zero, proposed_at_limit (numerical_order reciprocal_zero)⟩

end Dissertation.Phase2.Cuesta
