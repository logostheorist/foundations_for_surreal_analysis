import SurrealAnalysis.Trees.P2Order
import SurrealAnalysis.Fields.P2Arithmetic
import SurrealAnalysis.Uniformity.ConsequencesOfCuts
import SurrealAnalysis.Majorants.Equality

/-! The birthday counterexample in the introduction and cofinality and
basic genetic rules in §3.1. All rules below test arbitrary presentations.
A recursive call in a uniqueness proof is made only at a proper prefix. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Arithmetic
open Dissertation.SurdReview Dissertation.CutReview Dissertation.B060
open Dissertation.Phase2.Signs
open Ordinal (toSurreal)
variable {A B : Sides.{u}} {x y : Surreal.{u}} {n : ℕ}

def birthdayStep (f : Surreal.{u} → Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨f '' (A.L ∪ A.R), ∅⟩

theorem unique_birthday (f : Surreal.{u} → Surreal.{u})
    (h : ∀ x, Presents (birthdayStep f (canonical x)) (f x)) :
    f = fun x => toSurreal (length x) := by
  funext x
  induction x using Dissertation.Phase2.Order.wellFounded_prior.induction with
  | h x ih =>
    have e : birthdayStep f (canonical x) = rule (canonical x) :=
      congrArg (fun s => Sides.mk s ∅) (Set.image_congr fun _ ht =>
        ih _ (ht.elim And.left And.left))
    have p := h x
    rw [e] at p
    exact unique_value p (birthday_canonical x)

/-- The failing uniformity belongs to this rule, with no claim about other rules. -/
theorem not_uniform_birthday :
    ¬ ∃ f : Surreal.{u} → Surreal.{u},
      ∀ A x, Presents A x → Presents (birthdayStep f A) (f x) := by
  rintro ⟨f,h⟩
  obtain rfl := unique_birthday f (fun x => h _ _ (canonical_presents x))
  obtain ⟨A,B,a,b,p,q,ne⟩ := birthday_counterexample.{u}
  exact ne ((unique_value p (h _ _ a)).trans (unique_value (h _ _ b) q))

def Cofinal {α : Type*} [LE α] (F L : Set α) := ∀ t ∈ L, ∃ a ∈ F, t ≤ a
def Coinitial {α : Type*} [LE α] (F R : Set α) := ∀ t ∈ R, ∃ a ∈ F, a ≤ t

theorem dominates_iff : Dominates B A ↔ Cofinal B.L A.L ∧ Coinitial B.R A.R := Iff.rfl

/-- The manuscript uses G₂ in the first cut. Its right side dominates itself. -/
theorem cofinal_mixed {F₁ F₂ G₁ G₂ : Set Surreal.{u}} (p : Presents ⟨F₁,G₂⟩ x)
    (b : Between ⟨F₂,G₂⟩ x) (d : Dominates ⟨F₂,G₂⟩ ⟨F₁,G₁⟩) :
    Presents ⟨F₂,G₂⟩ x :=
  cofinal_value p ⟨d.1,fun r hr => ⟨r,hr,le_rfl⟩⟩ b

theorem mutually_cofinal (d : Dominates B A) (e : Dominates A B) :
    Presents A x ↔ Presents B x :=
  ⟨fun p => cofinal_value p d (transfer_between e p.1),
   fun p => cofinal_value p e (transfer_between d p.1)⟩

theorem coordinate_inverse {C : Fin n → Sides.{u}} {a : Inputs n} (h : PresentsTuple C a) :
    ∀ i, Dominates (C i) (canonical (a i)) := fun i => inverse_domination (h i)

theorem empty_products (x : Surreal.{u}) :
    (¬ ∃ v : Fin 2 → Surreal.{u}, ∀ i, v i ∈ (canonical (![0, x] i)).L) ∧
    (¬ ∃ v : Fin 2 → Surreal.{u}, ∀ i, v i ∈ (canonical (![0, x] i)).R) := by
  have no (y : Surreal.{u}) (h : Prior y 0) : False := by
    have a := prior_shorter h
    rw [length_zero] at a
    exact a.not_le (Ordinal.zero_le _)
  exact ⟨fun ⟨v,h⟩ => no (v 0) (h 0).1,fun ⟨v,h⟩ => no (v 0) (h 0).1⟩

theorem zero_rule : Presents (⟨∅,∅⟩ : Sides.{u}) 0 :=
  ⟨⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
    fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩

theorem id_rule (h : Presents A x) :
    Presents A (id x) ∧ Dominates A (canonical x) := ⟨h,inverse_domination h⟩

theorem projection_rule {C : Fin n → Sides.{u}} {a : Inputs n} (h : PresentsTuple C a)
    (i : Fin n) : Presents (projectSlots C i) (a i) ∧
      Dominates (projectSlots C i) (canonical (a i)) := by
  rw [project_slots_eq]
  exact projection_cut h i

def successorStep (f : Surreal.{u} → Surreal.{u}) (A : Sides.{u}) (x : Surreal.{u}) :=
  Sides.mk (insert x (f '' A.L)) (f '' A.R)

theorem successor_rule (h : Presents A x) :
    Presents (successorStep (· + 1) A x) (x+1) := by
  have p : Presents (⟨{0},∅⟩ : Sides.{u}) 1 := by
    refine ⟨⟨?_,fun _ t => False.elim t⟩,?_⟩
    · rintro _ rfl
      exact zero_lt_one
    · intro y b
      rw [← emb_unit,length_ordinal]
      by_contra! l
      exact (b.1 _ rfl).ne' (length_eq_zero_iff.mp (Ordinal.lt_one_iff_zero.mp l))
  simpa [sum,successorStep,Set.union_comm] using sum_uniform h p

theorem successor_domination (d : Dominates B A) (x : Surreal.{u}) :
    Dominates (successorStep (· + 1) B x) (successorStep (· + 1) A x) := by
  constructor
  · rintro _ (rfl | ⟨a,ha,rfl⟩)
    · exact ⟨_,Or.inl rfl,le_rfl⟩
    · obtain ⟨b,hb,l⟩ := d.1 _ ha
      exact ⟨_,Or.inr ⟨b,hb,rfl⟩,add_le_add_right l _⟩
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,l⟩ := d.2 _ ha
    exact ⟨_,⟨b,hb,rfl⟩,add_le_add_right l _⟩

theorem successor_unique (f : Surreal.{u} → Surreal.{u})
    (h : ∀ x, Presents (successorStep f (canonical x) x) (f x)) :
    f = (· + 1) := by
  funext x
  induction x using Dissertation.Phase2.Order.wellFounded_prior.induction with
  | h x ih =>
    have e : successorStep f (canonical x) x = successorStep (· + 1) (canonical x) x :=
      congrArg₂ Sides.mk (congrArg (insert x) (Set.image_congr fun _ t => ih _ t.1))
        (Set.image_congr fun _ t => ih _ t.1)
    have p := h x
    rw [e] at p
    exact unique_value p (successor_rule (canonical_presents x))

open Genetic

theorem typed_base (i : Fin n) :
    Admitted (fun _ : Inputs.{u} n => (0 : Surreal.{u})) ∧
    Admitted (fun x : Inputs.{u} n => x i) ∧
    Admitted (fun x : Inputs.{u} n => x i + 1) :=
  ⟨⟨.literal _⟩,⟨.coord i⟩,⟨.add (.coord i) (.literal 1)⟩⟩

end Dissertation.Phase2.Arithmetic
