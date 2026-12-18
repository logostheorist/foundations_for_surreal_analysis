import SurrealAnalysis.Adjunction.P2SignCompile
import SurrealAnalysis.BirthdayFields.P2SignInverse

/-! The presentation and rank estimates with the field premise discharged.
The set of interpretations has a single jointly indexed evaluation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Admission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 (VR)
open Facts (fieldTrees)
variable {n : ℕ} {I : Type u} {ar : I → ℕ} {f : Op.{u} n}

/-- For a specified graph the supremum over the roots suffices for all
reachable nodes and for every finite field term over that closure. -/
theorem presentation (dep : I → I → Prop) (kind : I → Rule.{u}) (wf : WellFounded dep)
    (G : ∀ i, Op.{u} (ar i)) (valid : ∀ i, Valid dep kind G i) (roots : Set I) :
    let m := ⨆ i : roots, cost dep kind wf i.val
    let H := fun j : ancestors dep roots => G j.val
    (∀ j ∈ ancestors dep roots, Invariant (G j) m) ∧
    (∀ k (g : Op k), Built (arity := fun j : ancestors dep roots => ar j.val) H g → Invariant g m) ∧
    (∀ g, Built (arity := fun j : ancestors dep roots => ar j.val) H (liftOne g) →
      VR g ≤ BVR g ∧ BVR g ≤ ↑m) := by
  refine ⟨fun _ h => reachable_preserved dep kind wf G fieldTrees valid roots h,
    fun _ _ h => reachable_terms dep kind wf G fieldTrees valid roots h,?_⟩
  intro g h
  exact ⟨(bridge g).1,(lift_bound g _).mp (reachable_terms dep kind wf G fieldTrees valid roots h)⟩

theorem chosen_codes (roots : Set Node.{u}) [Small.{u} roots] :
    ∃ D : Naming.{u}, Set.range D.name = ancestors edge roots ∧
      ∃ m : Ordinal.{u}, (∀ i, Invariant (D.interp i) m) ∧
        (∀ k (g : Op k), Built D.interp g → Invariant g m) ∧
        ∀ g, Built D.interp (liftOne g) → VR g ≤ BVR g ∧ BVR g ≤ ↑m := by
  obtain ⟨D,e⟩ := naming_exists roots
  exact ⟨D,e,commonLevel D.rel D.kind D.wf,
    all_nodes D.rel D.kind D.wf D.interp fieldTrees D.valid,
    fun _ _ h => all_terms D.rel D.kind D.wf D.interp fieldTrees D.valid h,
    fun _ h => unary_outputs D.rel D.kind D.wf D.interp fieldTrees D.valid h⟩

theorem accepted_bound (h : Compounds.Syntax.Generated f) :
    ∃ m : Ordinal.{u}, Invariant f m :=
  admission_bound fieldTrees (Compile.admitted h)

theorem family_bound (G : ∀ i, Op.{u} (ar i))
    (h : ∀ i, Compounds.Syntax.Generated (G i)) :
    ∃ m : Ordinal.{u}, (∀ i, Invariant (G i) m) ∧
      (∀ k (g : Op k), Built G g → Invariant g m) ∧
      ∀ g, Built G (liftOne g) → VR g ≤ BVR g ∧ BVR g ≤ ↑m := by
  obtain ⟨m,p⟩ := uniform_family fieldTrees G (fun i => Compile.admitted (h i))
  exact ⟨m,p,fun _ _ h => built_closed fieldTrees p h,
    fun g h => ⟨(bridge g).1,(lift_bound g m).mp (built_closed fieldTrees p h)⟩⟩

theorem unary_ranks (g : Surreal.{u} → Surreal.{u})
    (h : Compounds.Syntax.Generated (liftOne g)) : VR g < ⊤ ∧ BVR g < ⊤ :=
  unary_bounded fieldTrees g (Compile.admitted h)

theorem unary_family_bound (G : I → Surreal.{u} → Surreal.{u})
    (h : ∀ i, Compounds.Syntax.Generated (liftOne (G i))) :
    ∃ m : Ordinal.{u}, ∀ i, VR (G i) ≤ BVR (G i) ∧ BVR (G i) ≤ ↑m :=
  unary_family fieldTrees G (fun i => Compile.admitted (h i))

end Dissertation.Phase2.Signs.Admission
