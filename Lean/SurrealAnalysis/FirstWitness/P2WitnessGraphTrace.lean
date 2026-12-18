import SurrealAnalysis.Theories.P2WitnessAtomic
import SurrealAnalysis.Witnesses.P2WitnessStructures
import SurrealAnalysis.Ancestors.Generators
import SurrealAnalysis.FirstWitness.FirstWitnessHeight

/-! Foreword and §6.8. Restrict the graph without assuming a substructure.
Only after the totality test do we interpret function symbols on the trace. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.SurdReview
variable {B : Type*} {n : ℕ} {L : Language.{v,w}} {T U : Ordinal.{u}}

def graphTrace (A : Set B) (g : (Fin n → B) → B) (x : Fin n → A) (y : A) :=
  g (fun i => (x i).val) = y.val

theorem trace_total (A : Set B) (g : (Fin n → B) → B) :
    (∀ x, ∃! y, graphTrace A g x y) ↔ ∀ x, (∀ i, x i ∈ A) → g x ∈ A := by
  constructor
  · intro h x hx
    obtain ⟨y,e,_⟩ := h (fun i => ⟨x i,hx i⟩)
    exact (show g x = y.val from e).symm ▸ y.property
  · intro h x
    exact ⟨⟨_,h _ (fun i => (x i).property)⟩,rfl,fun _ e => Subtype.ext (Eq.symm e)⟩

theorem missing_row (A : Set B) (g : (Fin n → B) → B) (x : Fin n → A) :
    (∀ y, ¬graphTrace A g x y) ↔ g (fun i => (x i).val) ∉ A :=
  ⟨fun h p => h ⟨_,p⟩ rfl,fun h y e => h ((show _ = y.val from e).symm ▸ y.property)⟩

theorem negative_literals (A : Set B) [L.Structure A] (g : (Fin n → B) → B)
    (x : Fin n → A) (absent : g (fun i => (x i).val) ∉ A)
    (atom : A → L.Formula A) (atomic : ∀ y, (atom y).IsAtomic)
    (table : ∀ y, (atom y).Realize id ↔ graphTrace A g x y) (y : A) :
    Formula.equivSentence (atom y).not ∈ atomicDiagram L A :=
  .inr ⟨_,atomic y,fun h => (missing_row A g x).mpr absent y ((table y).mp h),rfl⟩

theorem closed_iff_traces [L.Structure B] (b : B → Ordinal.{u}) :
    ClosedAt L b T ↔ ∀ {k} (f : L.Functions k) x,
      ∃! y, graphTrace {z | b z < T} (Structure.funMap f) x y :=
  ⟨fun h _ f => (trace_total _ _).mpr (h f),fun h _ f => (trace_total _ _).mp (h f)⟩

theorem closed_of_maps [L.Structure (Tree U)]
    (H : ∀ {k}, L.Functions k → Inputs.{u} k → Surreal.{u})
    (pres : ∀ {k} (f : L.Functions k), TreeMap (H f) T)
    (agree : ∀ {k} (f : L.Functions k) (x : Fin k → Tree U),
      (∀ i, birthday (x i) < T) →
      (Structure.funMap f x).val = H f (fun i => (x i).val)) :
    ClosedAt L (@birthday U) T := by
  intro k f x hx
  unfold birthday
  rw [agree f x hx]
  exact pres f _ hx

theorem projection_iff (b : B → Ordinal.{u}) (R : (Fin n → B) → B → Prop) :
    {a | (∀ i, b (a i) < T) ∧ ∃ y, R a y ∧ b y < T} =
      {a | (∀ i, b (a i) < T) ∧ ∃ y, R a y} ↔
    ∀ a, (∀ i, b (a i) < T) → (∃ y, R a y) → sInf (b '' {y | R a y}) < T :=
  Dissertation.FirstWitnessHeight.projection b {a : Fin n → B | ∀ i, b (a i) < T} R T

end Dissertation.Phase2.Witness
