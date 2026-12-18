import SurrealAnalysis.Games.P2GameForms

/-! Normal play on the transfinite game tree. A positional strategy chooses
one legal move when possible. The opponent is free to choose any legal move.
No bound on depth or branching is required. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory
open scoped PGame
universe u

inductive Side where
  | left
  | right

open Side

def other : Side → Side
  | left => right
  | right => left

def Moves : Side → PGame.{u} → Type u
  | left => PGame.LeftMoves
  | right => PGame.RightMoves

def play : (p : Side) → (g : PGame.{u}) → Moves p g → PGame.{u}
  | left => PGame.moveLeft
  | right => PGame.moveRight

theorem play_isOption (p : Side) (g : PGame.{u}) (i : Moves p g) :
    PGame.IsOption (play p g i) g := by
  cases p
  · exact .moveLeft i
  · exact .moveRight i

theorem play_below {g x : PGame.{u}} (h : AtOrBelow x g) (p : Side) (i : Moves p x) :
    AtOrBelow (play p x i) g := by
  have k : PGame.Subsequent (play p x i) x := .single (play_isOption _ _ _)
  rcases h with rfl | h
  · exact .inr k
  · exact .inr (k.trans h)

/-- The domain of the strategy is exactly the positions with a legal move.
One can equivalently specify only the choices below a given root. -/
abbrev Strategy (p : Side) :=
  (g : PGame.{u}) → Nonempty (Moves p g) → Moves p g

abbrev LocalStrategy (p : Side) (g : PGame.{u}) :=
  (x : PGame.{u}) → AtOrBelow x g → Nonempty (Moves p x) → Moves p x

def restrict (p : Side) (g : PGame.{u}) (σ : Strategy.{u} p) :
    LocalStrategy p g := fun x _ h => σ x h

theorem extends_strategy {p : Side} {g : PGame.{u}} (σ : LocalStrategy p g) :
    ∃ τ : Strategy.{u} p, restrict p g τ = σ := by
  classical
  refine ⟨fun x h => if hx : AtOrBelow x g then σ x hx h else Classical.choice h, ?_⟩
  funext x hx h
  exact dif_pos hx

/-- The Boolean index is true when the player whose strategy we test moves
next. A normal-play win ends when the opponent has no move on their turn.
In misère play the player unable to move wins. -/
inductive Forces (p : Side) (σ : Strategy.{u} p) (misere : Bool) :
    Bool → PGame.{u} → Prop where
  | own {g : PGame.{u}} (h : Nonempty (Moves p g))
      (k : Forces p σ misere false (play p g (σ g h))) : Forces p σ misere true g
  | opp {g : PGame.{u}} (h : misere = false ∨ Nonempty (Moves (other p) g))
      (k : ∀ i, Forces p σ misere true (play (other p) g i)) : Forces p σ misere false g
  | mis {g : PGame.{u}} (h : misere = true)
      (k : IsEmpty (Moves p g)) : Forces p σ misere true g

/-- Existence of a strategy under the normal-play rule. -/
def Wins (p : Side) (first : Bool) (g : PGame.{u}) : Prop :=
  ∃ σ, Forces p σ false first g

/-- The game order tests for a prospective winner, in the two starting roles. -/
def Ahead : Side → Bool → PGame.{u} → Prop
  | left, true, g => 0 ⧏ g
  | left, false, g => 0 ≤ g
  | right, true, g => g ⧏ 0
  | right, false, g => g ≤ 0

theorem ahead_first (p : Side) (g : PGame.{u}) :
    Ahead p true g ↔ ∃ i, Ahead p false (play p g i) := by
  cases p
  · exact PGame.zero_lf_le
  · exact PGame.lf_zero_le

theorem ahead_second (p : Side) (g : PGame.{u}) :
    Ahead p false g ↔ ∀ i, Ahead p true (play (other p) g i) := by
  cases p
  · exact PGame.zero_le_lf
  · exact PGame.le_zero_lf

theorem forces_sound {p : Side} {σ : Strategy.{u} p} {first : Bool} {g : PGame.{u}}
    (h : Forces p σ false first g) : Ahead p first g := by
  induction h with
  | own h _ ih => exact (ahead_first _ _).mpr ⟨_, ih⟩
  | opp _ _ ih => exact (ahead_second _ _).mpr ih
  | mis h => cases h

/-- Choose a winning move at every position admitting one. The same
strategy works over all winning starts for this player. -/
def optimal (p : Side) : Strategy.{u} p := by
  classical
  exact fun g h => if w : ∃ i, Ahead p false (play p g i)
    then Classical.choose w else Classical.choice h

theorem optimal_move {p : Side} {g : PGame.{u}} (h : Ahead p true g) :
    ∃ m : Nonempty (Moves p g), Ahead p false (play p g (optimal p g m)) := by
  have w := (ahead_first _ _).mp h
  refine ⟨⟨Classical.choose w⟩, ?_⟩
  rw [optimal, dif_pos w]
  exact Classical.choose_spec w

theorem optimal_forces (p : Side) (g : PGame.{u}) (first : Bool) (h : Ahead p first g) :
    Forces p (optimal p) false first g := by
  induction g using PGame.wf_isOption.induction generalizing first with
  | h g ih =>
    cases first with
    | false =>
      exact .opp (.inl rfl) fun i =>
        ih _ (play_isOption _ _ i) true ((ahead_second _ _).mp h i)
    | true =>
      obtain ⟨m,hm⟩ := optimal_move h
      exact .own m (ih _ (play_isOption _ _ _) false hm)

theorem wins_iff (p : Side) (first : Bool) (g : PGame.{u}) :
    Wins p first g ↔ Ahead p first g :=
  ⟨fun ⟨_,h⟩ => forces_sound h, fun h => ⟨_,optimal_forces p g first h⟩⟩

theorem determined (p : Side) (first : Bool) (g : PGame.{u}) :
    Wins p first g ↔ ¬ Wins (other p) (!first) g := by
  rw [wins_iff, wins_iff]
  cases p <;> cases first <;> simp [Ahead, other]

theorem endgame (p : Side) :
    Wins p false (0 : PGame.{u}) ∧ ¬ Wins p true (0 : PGame.{u}) ∧
    (∃ σ, Forces p σ true true (0 : PGame.{u})) ∧
    (¬ ∃ σ, Forces p σ true false (0 : PGame.{u})) := by
  have no_move (q : Side) : IsEmpty (Moves q (0 : PGame.{u})) := by
    cases q <;> simp [Moves] <;> infer_instance
  refine ⟨?_, ?_, ⟨optimal p, .mis rfl (no_move p)⟩, ?_⟩
  · exact ⟨optimal p, .opp (.inl rfl) fun i => (no_move _).false i |>.elim⟩
  · rintro ⟨σ,h⟩
    cases h with
    | own m => exact (no_move _).false (Classical.choice m)
    | mis h => cases h
  · rintro ⟨σ,h⟩
    cases h with
    | opp h =>
      exact (no_move (other p)).false (Classical.choice (h.resolve_left (by decide)))

end Dissertation.Phase2.Games
