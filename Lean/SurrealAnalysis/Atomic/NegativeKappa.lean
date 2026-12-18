import SurrealAnalysis.Atomic.LogAtomic

/-! B161. Identify both canonical sides of a negative ordinal and
replace the real exponential orbit by the cofinal natural numbers. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}
open Dissertation.B045.Address
variable {a b : Ordinal.{u}} {y : Surreal.{u}}

theorem neg_prior (lt : b < a) : Prior (-(ord b)) (-(ord a)) := by
  have p := neg_lt_neg (toSurreal.strictMono lt)
  refine ⟨min_prefix (Or.inr ⟨p.le,le_rfl,?_⟩),p.ne'⟩
  intro z _ hi
  rw [length_neg,length_ordinal]
  have step := (neg_le_neg hi).trans (le_length (-z))
  rw [neg_neg,length_neg] at step
  exact toSurreal.le_iff_le.mp step

theorem neg_predecessors (h : Prior y (-(ord a))) :
    ∃ b < a, y = -(ord b) := by
  have lt := prior_shorter h
  rw [length_neg,length_ordinal] at lt
  exact ⟨_,lt,prefix_unique h.1 (neg_prior lt).1 (by rw [length_neg,length_ordinal])⟩

def negativeSides (l f : Surreal.{u} → Surreal.{u}) (a : Ordinal.{u}) : Sides.{u} :=
  ⟨Set.range low, {z | ∃ b < a, ∃ n : ℕ, z = l^[n] (f (-(ord b)))}⟩

theorem negative_cut (c : KCut e l f)
    (finite : ∀ n : ℕ, ∃ m, e^[n] 0 ≤ low m)
    (cofinal : ∀ m, ∃ n : ℕ, low m ≤ e^[n] 0) (i : Ordinal.{u}) :
    Presents (negativeSides l f i) (f (-(ord i))) := by
  have p := c (-(ord i))
  apply cofinal_value p
  · constructor
    · rintro _ (⟨n,rfl⟩|⟨x,hx,n,rfl⟩)
      · obtain ⟨m,le⟩ := finite n
        exact ⟨_,⟨m,rfl⟩,le⟩
      · obtain ⟨j,hj,rfl⟩ := neg_predecessors hx.1
        exact (lt_asymm hx.2 (neg_lt_neg (toSurreal.strictMono hj))).elim
    · rintro _ ⟨x,hx,n,rfl⟩
      obtain ⟨j,hj,rfl⟩ := neg_predecessors hx.1
      exact ⟨_,⟨j,hj,n,rfl⟩,le_rfl⟩
  · constructor
    · rintro _ ⟨m,rfl⟩
      obtain ⟨n,le⟩ := cofinal m
      exact le.trans_lt (p.1.1 _ (Or.inl ⟨n,rfl⟩))
    · rintro _ ⟨j,hj,n,rfl⟩
      exact p.1.2 _ ⟨_,⟨neg_prior hj,neg_lt_neg (toSurreal.strictMono hj)⟩,n,rfl⟩

theorem negative_simplest (p : Presents (negativeSides l f a) y) :
    (∀ m, low m < y) ∧ ∀ z, (∀ m, low m < z) →
      (∀ b < a, ∀ n : ℕ, z < l^[n] (f (-(ord b)))) → Extends y z := by
  refine ⟨fun m => p.1.1 _ ⟨m,rfl⟩,fun z hl hr => simplest p ⟨?_,?_⟩⟩
  · rintro _ ⟨m,rfl⟩
    exact hl m
  · rintro _ ⟨b,hb,n,rfl⟩
    exact hr b hb n

theorem positive_only : Presents (⟨{0},∅⟩ : Sides.{u}) 1 := by
  refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
  · rintro z hz
    rw [Set.mem_singleton_iff.mp hz]; exact zero_lt_one
  · intro x h
    rw [← emb_unit,length_ordinal]
    have lt := (h.1 0 rfl).trans_le (le_length x)
    rw [← Dissertation.B049.emb_zero] at lt
    exact Order.one_le_iff_pos.mpr (toSurreal.lt_iff_lt.mp lt)

end Dissertation.LogAtomic
