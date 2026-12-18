import SurrealAnalysis.Ranks.P2SignStep
import SurrealAnalysis.RecursiveBounds.CofinalOptions

/-! Separator tests and the unary primitive bounds. The cofinal family
of right options is also checked in the individual genetic grammar. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

variable {f : Unary.{u}} {A : Sides.{u}} {x : Surreal.{u}} {T : Ordinal.{u}}

theorem separator_iff (p : Presents A x) :
    length x < T ↔ ∃ y, Between A y ∧ length y < T :=
  ⟨fun h => ⟨x,p.1,h⟩,fun ⟨y,b,h⟩ => (p.2 y b).trans_lt h⟩

theorem bvr_separator (s : Surreal.{u} → Sides.{u}) (p : ∀ x, Presents (s x) (f x))
    (a : Ordinal.{u}) :
    BVR f ≤ ↑a ↔ ∀ d x, length x < phi (a+1) d →
      ∃ y, Between (s x) y ∧ length y < phi (a+1) d := by
  rw [uniform_iff]
  exact ⟨fun h d x hx => (separator_iff (p x)).mp (h d x hx),
    fun h d x hx => (separator_iff (p x)).mpr (h d x hx)⟩

theorem empty_separator :
    Presents (⟨∅,∅⟩ : Sides.{u}) 0 ∧
    ∀ a, ∃ y : Surreal.{u}, Between ⟨∅,∅⟩ y ∧ length y = a := by
  refine ⟨⟨by simp [Between],fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩,
    fun a => ⟨toSurreal a,by simp [Between],length_ordinal a⟩⟩

variable {I : Type u} {G : I → Unary.{u}} (o : Options G f) {m : Ordinal.{u}}
include o

theorem recursive_preservation (h : ∀ i, BVR (G i) ≤ ↑m) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑(m+1) :=
  option_ranks o (Facts.fieldTrees m) h

theorem recursive_growth (h : ∀ i, VR (G i) ≤ ↑m) :
    VR f ≤ BVR f ∧ BVR f ≤ ↑(m+2) := by
  rw [← one_add_one_eq_two,← add_assoc]
  exact option_growth o (Facts.fieldTrees (m+1)) h

theorem successor_iff (h : VR f ≤ ↑(m+1)) :
    VR f = ↑(m+1) ↔ ∃ d x, length x < eps d ∧
      ¬ ∃ z, (∀ i, o.left x i < z) ∧ (∀ j, z < o.right x j) ∧ length z < phi (m+1) d := by
  rw [separator_test o m h]
  push_neg
  rfl

omit o

open Compounds.Syntax
open Compounds

def towerRight : Family 1 oneArity.{u} :=
  ⟨ULift.{u} ℕ,fun i => plain (.lit (toSurreal (tower i.down)))⟩

theorem tower_slots (i : towerRight.{u}.index) : (towerRight.term i).slots = ∅ := by
  simp [towerRight,plain,Fraction.slots,Polynomial.slots]

theorem tower_rule :
    Accepted ids (⟨emptyFamily 1,towerRight⟩ : Rule 1 oneArity.{u}) (fun _ => 0) := by
  refine ⟨by decide,⟨fun i => PEmpty.elim i,fun _ => plain_positive _⟩,Eval.equiv_uniformity.mp ?_⟩
  intro x C q
  unfold Eval.output Rule.eval
  dsimp only
  rw [empty_values,slot_free (T := towerRight) q tower_slots
    (fun i : ULift.{u} ℕ => toSurreal (tower i.down)) (fun _ _ => plain_value _ _ _ _)]
  refine ⟨⟨fun _ h => False.elim h,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact zeroOptions.gt (x 0) i
  intro y _
  rw [length_zero]
  exact Ordinal.zero_le _

end Dissertation.Phase2.Signs.Ranks
