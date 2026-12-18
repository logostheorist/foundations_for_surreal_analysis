import SurrealAnalysis.Existential.OrderedGroups
import SurrealAnalysis.Existential.RealClosed
import SurrealAnalysis.Cuts.Simplicity

/-! The optional surreal realization. An internal separator precedes the use of initiality. -/
noncomputable section
universe u
namespace Dissertation.ClusterG
open Dissertation.SurdReview Dissertation.B025

variable {A : Type*} [LinearOrderedAddCommGroup A]

def InitialImage (j : A → Surreal.{u}) : Prop :=
  ∀ a x, Extends x (j a) → ∃ c, j c = x

def bounds (j : A → Surreal.{u}) (L R : Finset A) : Sides.{u} :=
  ⟨j '' (L : Set A), j '' (R : Set A)⟩

theorem initial_gap {j : A → Surreal.{u}} (hj : StrictMono j) (initial : InitialImage j)
    (mid : Interior A) {d : A} (hd : 0 < d) (L R : Finset A)
    (sep : ∀ l ∈ L, ∀ r ∈ R, l < r) :
    ∃! x, Presents (bounds j L R) x ∧ ∃ c, j c = x := by
  obtain ⟨a, la, ar⟩ := finite_gap mid hd L R sep
  have ha : Between (bounds j L R) (j a) := by
    constructor
    · rintro _ ⟨l, hl, rfl⟩
      exact hj (la l hl)
    · rintro _ ⟨r, hr, rfl⟩
      exact hj (ar r hr)
  obtain ⟨x, hx, uniq⟩ := exists_value ⟨_, ha⟩
  exact ⟨x, ⟨hx, initial a x (simplest hx ha)⟩, fun y hy => uniq y hy.1⟩

/-- Apply to the finite set of polynomial values at a *given* input. -/
theorem positive_cut {j : A → Surreal.{u}} (hj : StrictMono j) (initial : InitialImage j)
    (mid : Interior A) {d : A} (hd : 0 < d) (R : Finset A) :
    (∃! x, Presents (bounds j {0} R) x ∧ ∃ c, j c = x) ↔ ∀ r ∈ R, 0 < r := by
  constructor
  · rintro ⟨x, ⟨hx, _⟩, _⟩ r hr
    have h0 : j 0 < x := hx.1.1 _ ⟨0, Finset.mem_singleton_self _, rfl⟩
    exact hj.lt_iff_lt.mp (h0.trans (hx.1.2 _ ⟨r, hr, rfl⟩))
  · intro h
    apply initial_gap hj initial mid hd
    intro l hl
    rw [Finset.mem_singleton.mp hl]
    exact h

end Dissertation.ClusterG
