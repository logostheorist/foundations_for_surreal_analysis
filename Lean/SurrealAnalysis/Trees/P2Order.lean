import SurrealAnalysis.Trees.P2SignSequence
import SurrealAnalysis.Cuts.BirthdayCuts
import SurrealAnalysis.Initial.Intervals
import Mathlib.Order.Interval.Set.OrdConnected

/-! Background, Theorem 1. All predicates live on the actual surreal quotient.
Convexity and minimality make sense without smallness. Small sides are needed
only when deducing inhabitation from separation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Order
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs
variable {C : Set Surreal.{u}} {A : Sides.{u}} {x y z : Surreal.{u}}

/-- The strict interior formulation, including coincident or reversed endpoints. -/
theorem convex_iff : C.OrdConnected ↔
    ∀ x ∈ C, ∀ y ∈ C, ∀ z, x < z → z < y → z ∈ C := by
  constructor
  · exact fun h _ hx _ hy _ a b => h.out hx hy ⟨a.le,b.le⟩
  · exact fun h => Set.ordConnected_of_Ioo (fun _ hx _ hy _ _ hz => h _ hx _ hy _ hz.1 hz.2)

/-- Strict order underlying simplicity, independently of the linear order. -/
theorem wellFounded_prior : WellFounded (@Prior.{u}) :=
  (InvImage.wf (@length.{u}) wellFounded_lt).mono (fun _ _ h => prior_shorter h)

theorem simplicity_order : IsPartialOrder Surreal.{u} Extends where
  refl := extends_refl
  trans := fun _ _ _ => extends_trans
  antisymm := fun _ _ => extends_antisymm

theorem between_convex (A : Sides.{u}) : Set.OrdConnected {x | Between A x} := by
  constructor
  intro a ha b hb y h
  exact ⟨fun t ht => (ha.1 t ht).trans_le h.1, fun t ht => h.2.trans_lt (hb.2 t ht)⟩

theorem cone_convex (x : Surreal.{u}) : Set.OrdConnected {y | Extends x y} := by
  simp_rw [← canonical_interval]
  exact between_convex _

/-- A minimum in the birthday image of a convex predicate is a least
element in the prefix order. No choice of a cofinal parameter set is needed. -/
theorem minimum_iff (hc : C.OrdConnected) (hx : x ∈ C) :
    (∀ y ∈ C, length x ≤ length y) ↔ ∀ y ∈ C, Extends x y := by
  refine ⟨fun h y hy => min_prefix ?_,fun h y hy => (h y hy).1⟩
  rcases le_total x y with l | l
  · exact Or.inl ⟨le_rfl,l,fun _ a b => h _ (hc.out hx hy ⟨a,b⟩)⟩
  · exact Or.inr ⟨l,le_rfl,fun _ a b => h _ (hc.out hy hx ⟨a,b⟩)⟩

theorem simplest_convex (hc : C.OrdConnected) (hn : C.Nonempty) :
    ∃! x, x ∈ C ∧ ∀ y ∈ C, Extends x y := by
  obtain ⟨x,hx,e⟩ := csInf_mem (hn.image length)
  have least := (minimum_iff hc hx).mp
    (fun y hy => e.trans_le (csInf_le' (s := length '' C) ⟨y,hy,rfl⟩))
  exact ⟨x,⟨hx,least⟩,fun y h => extends_antisymm (h.2 _ hx) (least y h.1)⟩

theorem cut_realization (s : Separated A) [Small.{u} A.L] [Small.{u} A.R] :
    {x | Between A x}.Nonempty ∧ Set.OrdConnected {x | Between A x} ∧
    ∃! x, Between A x ∧ ∀ y, Between A y → Extends x y := by
  obtain ⟨x,p,_⟩ := small_value s
  exact ⟨⟨x,p.1⟩,between_convex A,simplest_convex (between_convex A) ⟨x,p.1⟩⟩

/-- This instantiates the premise of the nested interval theorem from B107. -/
theorem complete : B107.Complete.{u} Surreal.{u} := by
  intro L R hl hr h
  exact (cut_realization (A := ⟨L,R⟩) h).1

theorem nested : B107.Nested.{u} Surreal.{u} :=
  B107.nested_of_complete complete

theorem dense_linear_order :
    DenselyOrdered Surreal.{u} ∧ NoMinOrder Surreal.{u} ∧ NoMaxOrder Surreal.{u} := by
  have sm (x : Surreal.{u}) : Small.{u} ({x} : Set Surreal.{u}) :=
    stage_small _ (length x + 1) (fun a h => by rw [show a = x from h]; exact Order.lt_succ _)
  have se : Small.{u} (∅ : Set Surreal.{u}) :=
    stage_small _ 0 (fun _ h => False.elim h)
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro x y h
    obtain ⟨z,hz⟩ := complete {x} {y} (sm x) (sm y) (by
      rintro _ rfl _ rfl
      exact h)
    exact ⟨z,hz.1 x rfl,hz.2 y rfl⟩
  · intro x
    obtain ⟨z,hz⟩ := complete ∅ {x} se (sm x) (fun _ h => False.elim h)
    exact ⟨z,hz.2 x rfl⟩
  · intro x
    obtain ⟨z,hz⟩ := complete {x} ∅ (sm x) se (fun _ _ _ h => False.elim h)
    exact ⟨z,hz.1 x rfl⟩

end Dissertation.Phase2.Order
