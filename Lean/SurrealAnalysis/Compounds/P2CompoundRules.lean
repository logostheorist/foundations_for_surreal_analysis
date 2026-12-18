import Mathlib.SetTheory.Surreal.Basic
import Mathlib.SetTheory.Game.Birthday

/-! The nine binary play rules in §3.1 on forms with set-sized options.
The termination tests are about empty move sets, never about value zero. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory
open scoped Classical PGame
universe u

def Terminal (x : PGame.{u}) : Prop := IsEmpty x.LeftMoves ∧ IsEmpty x.RightMoves

/-- Options of the two single moves and the joint move on one side. -/
def alternatives {A B : Type u} (a : A → PGame.{u}) (b : B → PGame.{u})
    (c : A → B → PGame.{u}) : A ⊕ B ⊕ (A × B) → PGame.{u} :=
  Sum.elim a (Sum.elim b (Function.uncurry c))

inductive Rule where
  | conjunctive
  | selective
  | diminished
  | continued
  | shortened
  | ordinal
  | side
  | sequential

open Rule

/-- The disjunctive rule uses Mathlib's addition directly. -/
def disjunctive (x y : PGame.{u}) : PGame.{u} := x + y

/-- First recurse in the first component, obtaining full functions,
then in the second. This makes simultaneous moves available as well. -/
def compound (r : Rule) (g : PGame.{u}) : PGame.{u} → PGame.{u} :=
  PGame.moveRecOn g fun x xl xr y =>
    PGame.moveRecOn y fun y yl yr =>
      let joint : PGame.{u} := .mk (x.LeftMoves × y.LeftMoves) (x.RightMoves × y.RightMoves)
        (fun i => xl i.1 (y.moveLeft i.2)) (fun j => xr j.1 (y.moveRight j.2))
      let one : PGame.{u} := .mk (x.LeftMoves ⊕ y.LeftMoves) (x.RightMoves ⊕ y.RightMoves)
        (Sum.elim (fun i => xl i y) yl) (Sum.elim (fun j => xr j y) yr)
      let any : PGame.{u} := .mk _ _
        (alternatives (fun i => xl i y) yl (fun i j => xl i (y.moveLeft j)))
        (alternatives (fun i => xr i y) yr (fun i j => xr i (y.moveRight j)))
      match r with
      | .conjunctive => joint
      | .selective => any
      | .diminished => if Terminal x ∨ Terminal y then 0 else one
      | .continued => if Terminal x ∨ Terminal y then x + y else joint
      | .shortened => if Terminal x ∨ Terminal y then 0 else any
      | .ordinal => .mk _ _ (Sum.elim x.moveLeft yl) (Sum.elim x.moveRight yr)
      | .side => .mk _ _ (Sum.elim (fun i => xl i y) y.moveLeft)
          (Sum.elim x.moveRight yr)
      | .sequential => if Terminal x then y else
          .mk x.LeftMoves x.RightMoves (fun i => xl i y) (fun j => xr j y)

abbrev sel := compound.{u} .selective

theorem selective_eq (x y : PGame.{u}) : sel x y =
    .mk _ _
      (alternatives (fun i => sel (x.moveLeft i) y) (fun j => sel x (y.moveLeft j))
        (fun i j => sel (x.moveLeft i) (y.moveLeft j)))
      (alternatives (fun i => sel (x.moveRight i) y) (fun j => sel x (y.moveRight j))
        (fun i j => sel (x.moveRight i) (y.moveRight j))) := by
  cases x
  cases y
  rfl

/-- Agreement of both sets of option values suffices for equality of values. -/
theorem same_options {x y : PGame.{u}}
    (l : Set.range (fun i => (⟦x.moveLeft i⟧ : Game)) =
      Set.range (fun i => (⟦y.moveLeft i⟧ : Game)))
    (r : Set.range (fun j => (⟦x.moveRight j⟧ : Game)) =
      Set.range (fun j => (⟦y.moveRight j⟧ : Game))) : x ≈ y := by
  constructor <;> rw [PGame.le_def]
  · constructor
    · intro i
      obtain ⟨j,hj⟩ := Set.ext_iff.mp l _ |>.mp (Set.mem_range_self i)
      exact .inl ⟨j,(PGame.equiv_iff_game_eq.mpr hj).2⟩
    · intro j
      obtain ⟨i,hi⟩ := Set.ext_iff.mp r _ |>.mpr (Set.mem_range_self j)
      exact .inr ⟨i,(PGame.equiv_iff_game_eq.mpr hi).1⟩
  · constructor
    · intro j
      obtain ⟨i,hi⟩ := Set.ext_iff.mp l _ |>.mpr (Set.mem_range_self j)
      exact .inl ⟨i,(PGame.equiv_iff_game_eq.mpr hi).2⟩
    · intro i
      obtain ⟨j,hj⟩ := Set.ext_iff.mp r _ |>.mp (Set.mem_range_self i)
      exact .inr ⟨j,(PGame.equiv_iff_game_eq.mpr hj).1⟩

end Dissertation.Phase2.Compounds
