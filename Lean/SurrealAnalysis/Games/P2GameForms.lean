import Mathlib.SetTheory.Game.Birthday

/-! Partizan game forms, their recursive identity and the formal birthday stages (§2.1). -/

noncomputable section
namespace Dissertation.Phase2.Games

open SetTheory
open scoped PGame NaturalOps
universe u

/-- A position in a ruleset carries its moves in the form itself. -/
structure Ruleset where
  positions : Set PGame.{u}
  small_positions : Small.{u} positions
  complexity : positions → ℕ

/-- Include the starting position, so that strategy choices include the first move. -/
def AtOrBelow (x g : PGame.{u}) : Prop := x = g ∨ x.Subsequent g

/-- Equality of the two sets of options, recursively and in both directions.
Repetitions of an identical option do not affect this relation. -/
def Identical (x y : PGame.{u}) : Prop :=
  (∀ i, ∃ j, Identical (x.moveLeft i) (y.moveLeft j)) ∧
  (∀ j, ∃ i, Identical (x.moveLeft i) (y.moveLeft j)) ∧
  (∀ i, ∃ j, Identical (x.moveRight i) (y.moveRight j)) ∧
  (∀ j, ∃ i, Identical (x.moveRight i) (y.moveRight j))
termination_by x
decreasing_by all_goals simp

variable {x y z : PGame.{u}}

@[refl] theorem Identical.refl (x : PGame.{u}) : Identical x x := by
  induction x using PGame.moveRecOn with
  | _ x l r =>
    rw [Identical]
    exact ⟨fun i => ⟨i, l i⟩, fun i => ⟨i, l i⟩, fun i => ⟨i, r i⟩, fun i => ⟨i, r i⟩⟩

@[symm] theorem Identical.symm (h : Identical x y) : Identical y x := by
  induction x using PGame.moveRecOn generalizing y with
  | _ x l r =>
    rw [Identical] at h
    obtain ⟨a, b, c, d⟩ := h
    rw [Identical]
    exact ⟨fun j => (b j).imp fun i h => l i h, fun i => (a i).imp fun _ h => l i h,
      fun j => (d j).imp fun i h => r i h, fun i => (c i).imp fun _ h => r i h⟩

@[trans] theorem Identical.trans (h : Identical x y) (k : Identical y z) :
    Identical x z := by
  induction x using PGame.moveRecOn generalizing y z with
  | _ x l r =>
    rw [Identical] at h
    obtain ⟨a, b, c, d⟩ := h
    rw [Identical] at k ⊢
    obtain ⟨e, f, g, h⟩ := k
    refine ⟨fun i => ?_, fun j => ?_, fun i => ?_, fun j => ?_⟩
    · obtain ⟨m, hm⟩ := a i
      exact (e m).imp fun _ hj => l i hm hj
    · obtain ⟨m, hm⟩ := f j
      exact (b m).imp fun i hi => l i hi hm
    · obtain ⟨m, hm⟩ := c i
      exact (g m).imp fun _ hj => r i hm hj
    · obtain ⟨m, hm⟩ := h j
      exact (d m).imp fun i hi => r i hi hm

theorem Identical.equiv (h : Identical x y) : x ≈ y := by
  induction x using PGame.moveRecOn generalizing y with
  | _ x l r =>
    rw [Identical] at h
    obtain ⟨a, b, c, d⟩ := h
    constructor <;> rw [PGame.le_def]
    · exact ⟨fun i => .inl ((a i).imp fun _ h => (l i h).1),
        fun j => .inr ((d j).imp fun i h => (r i h).1)⟩
    · exact ⟨fun j => .inl ((b j).imp fun i h => (l i h).2),
        fun i => .inr ((c i).imp fun _ h => (r i h).2)⟩

def Impartial (g : PGame.{u}) : Prop :=
  ∀ x, AtOrBelow x g →
    (∀ i, ∃ j, Identical (x.moveLeft i) (x.moveRight j)) ∧
    (∀ j, ∃ i, Identical (x.moveLeft i) (x.moveRight j))

def Partizan (g : PGame.{u}) : Prop := ¬ Impartial g

/-- Games constructed by day α, including all earlier forms. -/
def Stage (α : Ordinal.{u}) (g : PGame.{u}) : Prop := g.birthday ≤ α

theorem stage_iff (α : Ordinal.{u}) (g : PGame.{u}) :
    Stage α g ↔
      (∀ i, ∃ β < α, Stage β (g.moveLeft i)) ∧
      (∀ j, ∃ β < α, Stage β (g.moveRight j)) := by
  constructor
  · intro h
    exact ⟨fun i => ⟨_, (PGame.birthday_moveLeft_lt i).trans_le h, le_rfl⟩,
      fun j => ⟨_, (PGame.birthday_moveRight_lt j).trans_le h, le_rfl⟩⟩
  · rintro ⟨l,r⟩
    apply le_of_not_gt
    intro h
    rcases PGame.lt_birthday_iff.mp h with ⟨i,hi⟩ | ⟨j,hj⟩
    · obtain ⟨β,hβ,hb⟩ := l i
      exact (not_le_of_gt hβ) (hi.trans hb)
    · obtain ⟨β,hβ,hb⟩ := r j
      exact (not_le_of_gt hβ) (hj.trans hb)

theorem formal_birthday_least (g : PGame.{u}) :
    IsLeast {α | Stage α g} g.birthday := by
  simp only [IsLeast, lowerBounds, Set.mem_setOf_eq, Stage]
  exact ⟨le_rfl, fun _ h => h⟩

def ValueStage (α : Ordinal.{u}) : Set Game.{u} :=
  {v | ∃ g, Stage α g ∧ (⟦g⟧ : Game) = v}

theorem valueStage_iff (α : Ordinal.{u}) (v : Game.{u}) :
    v ∈ ValueStage α ↔ v.birthday ≤ α := by
  constructor
  · rintro ⟨g,h,rfl⟩
    exact (Game.birthday_quot_le_pGameBirthday g).trans h
  · intro h
    obtain ⟨g, hg, hb⟩ := Game.birthday_eq_pGameBirthday v
    exact ⟨g, hb.trans_le h, hg⟩

theorem no_infinite_play (g : ℕ → PGame.{u}) :
    ¬ ∀ i, PGame.IsOption (g (i + 1)) (g i) := by
  intro hs
  have step : ∀ i, (g (i + 1)).birthday < (g i).birthday := by
    intro i
    generalize h : g i = y
    generalize k : g (i + 1) = x
    have hi := hs i
    rw [h,k] at hi
    cases hi with
    | moveLeft i => exact PGame.birthday_moveLeft_lt i
    | moveRight j => exact PGame.birthday_moveRight_lt j
  obtain ⟨a, ha⟩ := csInf_mem (Set.range_nonempty fun i => (g i).birthday)
  exact (not_le_of_gt (step a)) (ha.trans_le (csInf_le' (Set.mem_range_self (a + 1))))

/-- A strict cut-off is closed under sums when it is closed under natural addition. -/
theorem sum_strict {α : Ordinal.{u}}
    (h : ∀ a b : Ordinal.{u}, a < α → b < α → a ♯ b < α)
    {v w : Game.{u}} (hv : v.birthday < α) (hw : w.birthday < α) :
    (v + w).birthday < α := (Game.birthday_add_le v w).trans_lt (h _ _ hv hw)

end Dissertation.Phase2.Games
