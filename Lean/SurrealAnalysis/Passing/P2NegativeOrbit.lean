import SurrealAnalysis.Passing.P2Passing
import SurrealAnalysis.Trees.P2Order

/-! Addendum 2, remark after Theorem 66. Construct the cited positive
infinitesimal by an alternating cut in the actual surreal quotient. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal)
open Dissertation.ChainReview
local notation "ι" => Ordinal.toSurreal
variable {x y z : Surreal.{u}} {p q r : Pair.{u}}
open Cuesta Signs
open B045 (Dom)
open Passing (Index)
open B025 (Extends Separated)

def F (x : Surreal.{u}) := omegaMap (-x)

theorem anti : StrictAnti F.{u} := fun _ _ l => Passing.Iteration.omega_strict (neg_lt_neg l)

theorem pos (x : Surreal.{u}) : 0 < F x := omega_pos _

def lower : ℕ → Surreal.{u}
  | 0 => 0
  | n+1 => F (F (lower n))

theorem lower_lt (n : ℕ) : lower.{u} n < lower (n+1) := by
  induction n with
  | zero => exact pos _
  | succ n ih => exact anti (anti ih)

theorem cross (i j : ℕ) : lower.{u} i < F (lower j) := by
  induction i generalizing j with
  | zero => exact pos _
  | succ i ih =>
    apply anti
    cases j with
    | zero => exact pos _
    | succ j => exact anti (ih j)

def interval : Sides.{u} := ⟨Set.range lower, Set.range (fun i => F (lower i))⟩

theorem criterion : Between interval x ↔ ∀ i, lower i < x ∧ x < F (lower i) := by
  constructor
  · exact fun h i => ⟨h.1 _ ⟨i,rfl⟩,h.2 _ ⟨i,rfl⟩⟩
  intro h
  constructor
  · rintro _ ⟨i,rfl⟩; exact (h i).1
  rintro _ ⟨i,rfl⟩; exact (h i).2

theorem forward (h : Between interval x) : Between interval (F x) := by
  refine criterion.mpr fun i => ⟨?_,anti ((criterion.mp h i).1)⟩
  cases i with
  | zero => exact pos _
  | succ i => exact anti ((criterion.mp h i).2)

theorem backward (h : Between interval x) : Between interval (-ind x) := by
  have k := criterion.mp h
  have p : 0 < x := (k 0).1
  apply criterion.mpr
  intro i
  have u : ind x ≤ -lower (i+1) :=
    (ind_le_iff p.ne').mpr (B047.posDom p.le (k (i+1)).2.le)
  have l : -F (lower (i+1)) ≤ ind x :=
    (le_ind_iff p.ne').mpr (B047.posDom (pos _).le (k (i+2)).1.le)
  constructor
  · exact (lower_lt _).trans_le (by simpa only [neg_neg] using neg_le_neg u)
  exact (neg_le.mp l).trans_lt (anti (lower_lt _))

theorem solution : ∃! a : Surreal.{u}, a = omegaMap (-a) := by
  have s : Separated interval.{u} := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact cross _ _
  haveI : Small.{u} interval.{u}.L := small_range _
  haveI : Small.{u} interval.{u}.R := small_range _
  obtain ⟨_,_,a,⟨h,g⟩,_⟩ := Phase2.Order.cut_realization s
  have p : 0 < a := (criterion.mp h 0).1
  have q := omega_prefix (reverse_prefix (g _ (backward h)))
  rw [neg_neg] at q
  have eq : a = F a := extends_antisymm (g _ (forward h))
    (extends_trans q (omega_first p (ind_spec p.ne')))
  refine ⟨a,eq,?_⟩
  intro b e
  change b = F b at e
  rcases lt_trichotomy b a with l|l|l
  · exact ((anti l).not_le (e.ge.trans (l.le.trans eq.le))).elim
  · exact l
  exact ((anti l).not_le (eq.ge.trans (l.le.trans e.le))).elim

theorem negative_orbit : ∃ a : Surreal.{u}, 0 < a ∧ ¬Dom (omegaMap a) 1 ∧ ¬Dom 1 (-a) ∧
    Index (omegaMap a) a ∧ Index (-omegaMap a) a ∧ Index a (-a) ∧ Index (-a) (-a) ∧
    omegaMap (-a) ≠ -a := by
  obtain ⟨a,h,_⟩ := solution.{u}
  obtain ⟨u,v,w,t⟩ := Passing.Single.gonshor_orbit a h
  exact ⟨a,(pos a).trans_eq h.symm,u,v,w,⟨Dom.of_le (abs_neg _).le,Dom.of_le (abs_neg _).ge⟩,t⟩

end Dissertation.Phase2.Reduction
