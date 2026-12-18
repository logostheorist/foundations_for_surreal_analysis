import SurrealAnalysis.Transfer.P2WitnessAvoid

/-! Proposition N. Exact external real-algebraic inputs, separated
from the verified finite diagram and compactness arguments. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language
open scoped Classical

def System {K F : Type*} [LinearOrderedField F] (S : Finset (Atom K)) (p : K → F) (t : F) :=
  ∀ a ∈ S, Atom.holds p t a

def FieldTransfer :=
  ∀ (S : Finset (Atom base.{u})) (t : ℝ), (∃ p, System S p (inc.{u} t)) →
    ∃ p, System S p t

def Marked {K : Type*} (S : Finset (Atom K)) : Finset K :=
  S.biUnion (fun a => match a with
    | .large x => {x}
    | _ => ∅)

theorem marked_iff {K : Type*} (S : Finset (Atom K)) (x : K) :
    x ∈ Marked S ↔ Atom.large x ∈ S := by
  rw [Marked,Finset.mem_biUnion]
  constructor
  · rintro ⟨a,h,p⟩
    cases a <;> simp at p
    rwa [p]
  · exact fun h => ⟨_,h,Finset.mem_singleton_self _⟩

def TameSelection (K : Type*) :=
  ∀ S : Finset (Atom K), (∀ t : ℝ, 0 < t → ∃ p, System S p t) →
    ∃ f : K → ℝ → ℝ, (∀ t > 0, System S (fun x => f x t) t) ∧
      (∀ x ∈ Marked S, UnaryTame (f x))

theorem large_above_real {x : base.{u}} (h : ∀ n : ℕ, (n : base) < x) (t : ℝ) :
    inc t < x := by
  obtain ⟨n,l⟩ := exists_nat_gt t
  exact (inc_strict l).trans ((map_natCast _ _).trans_lt (h n))

theorem original {S : Finset (Atom base.{u})} (h : Correct S) (t : ℝ) :
    System S id (inc t) := by
  intro a ha
  have c := h a ha
  cases a <;> try exact c
  exact large_above_real c _

theorem specialize (transfer : FieldTransfer.{u}) (selection : TameSelection base.{u})
    (S : Finset (Atom base.{u})) (h : Correct S) : ∃ p, Realized S p := by
  obtain ⟨f,s,k⟩ := selection S (fun t _ => transfer S t ⟨_,original h t⟩)
  have grows (i : base.{u}) (hi : i ∈ Marked S) (t : ℝ) (p : 0 < t) : t < f i t :=
    s t p _ ((marked_iff _ _).mp hi)
  obtain ⟨t,p,good⟩ := avoid_integers _ f k grows
  refine ⟨fun x => f x t,?_⟩
  intro a ha
  have e := s _ p _ ha
  cases a <;> try exact e
  exact good _ ((marked_iff _ _).mpr ha)

theorem obstruction (transfer : FieldTransfer.{u}) (selection : TameSelection base.{u}) :
    ¬ ModelCompleteAt (language.{u+1}.completeTheory base.{u}) ∧
    ¬ ModelCompleteAt (trueFragment language.{u+1} base.{u}) :=
  complete_and_fragment (real_moves (specialize transfer selection))

end Dissertation.Phase2.Witness.Naturals
