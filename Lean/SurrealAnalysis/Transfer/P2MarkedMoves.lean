import SurrealAnalysis.Transfer.P2WitnessTransfer

/-! Proposition H4. The two open displacement intervals are tested
against the same finite diagram. Keep the external tame choice and
ordered field transfer hypotheses visible. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open Dissertation.B060 Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Facts
open FirstOrder FirstOrder.Language ClusterH
open scoped Classical

def RaySelection (K : Type*) :=
  ∀ S : Finset (Atom K), (∀ t : ℝ, 0 < t → ∃ p, System S p t) →
    ∃ f : K → ℝ → ℝ, (∀ t > 0, System S (fun x => f x t) t) ∧
      ∀ x ∈ Marked S, UnaryTame (f x) ∧ ∀ T : ℝ, ∃ R, ∀ y > R, ∃ t > T, f x t = y

theorem tame_of_ray {K : Type*} (h : RaySelection K) : TameSelection K := by
  intro S a
  obtain ⟨f,b,c⟩ := h S a
  exact ⟨f,b,fun x p => (c x p).1⟩

theorem unlimited (n : ℕ) : (n : base.{u}) < distinguished := by
  change (epsilonField (eps_omega_fixed 0)).subtype (n : base.{u}) < Ordinal.toSurreal Ordinal.omega0
  rw [map_natCast,← Compounds.Grid.nat_embedding]
  exact Ordinal.toSurreal.strictMono (Ordinal.nat_lt_omega0 _)

theorem position (transfer : FieldTransfer.{u}) (selection : RaySelection base.{u})
    (a b : ℝ) (ab : a < b) (s : Finset (Test language.{u+1} base.{u})) :
    ∃ p : base.{u} → ℝ, (∀ d ∈ s, Holds (inc ∘ p) d) ∧
      ∃ n : ℕ, a < n - p distinguished ∧ n - p distinguished < b := by
  obtain ⟨D,c,e⟩ := compile s
  let S := insert (Atom.large distinguished) D
  have good : Correct S := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|k
    · exact unlimited
    exact c v k
  obtain ⟨f,l,h⟩ := selection S (fun t _ => transfer S t ⟨_,original good t⟩)
  have k : distinguished ∈ Marked S := (marked_iff _ _).mpr (Finset.mem_insert_self _ _)
  have r (i : Marked S) := finite_tail (h i i.property).1
    (fun t p => l t p _ ((marked_iff _ _).mp i.property))
  choose T fib using r
  obtain ⟨R,uR⟩ := (Set.finite_range T).bddAbove
  let F := Fintype.equivFin (↥(Marked S))
  let z := fun j => f (F.symm j).val
  have fin (j) (n : ℕ) : {t | max R 0 < t ∧ z j t = n}.Finite := by
    apply (fib (F.symm j) n).subset
    exact fun _ p => ⟨lt_of_le_of_lt (uR (Set.mem_range_self _)) (max_lt_iff.mp p.1).1,p.2⟩
  obtain ⟨t,p,n,bnd⟩ := B064.displacement a b ab _ z (max R 0) ((h _ k).2 _) fin
  refine ⟨fun x => f x t,e _ ?_,bnd⟩
  intro v hv
  have d : v ∈ S := Finset.mem_insert_of_mem hv
  have g := l t (max_lt_iff.mp p).2 v d
  cases v with
  | large x =>
    have m := (marked_iff S x).mpr d
    simpa [z] using n (F ⟨x,m⟩)
  | _ => exact g

end Dissertation.Phase2.Witness.Naturals
