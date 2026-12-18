import SurrealAnalysis.Games.P2GameOutcome

/-! The definition of a polynomial-time solution in §2.1, with an explicit
encoding and the ruleset's own input complexity. This is a definition, not
an assertion that every collection of positions has such an encoding. -/

namespace Dissertation.Phase2.Games
universe u

/-- A deterministic binary tape with a separate blank symbol and finitely
many states. Halting returns a label. -/
structure Machine where
  states : ℕ
  start : Fin states
  instruction : Fin states → Option Bool → Label ⊕ (Fin states × Option Bool × Bool)

namespace Machine

structure Config (m : Machine) where
  state : Fin m.states
  left : List (Option Bool)
  here : Option Bool
  right : List (Option Bool)

def initial (m : Machine) (word : List Bool) : m.Config :=
  ⟨m.start,[],word.head?,word.tail.map some⟩

def step (m : Machine) (c : m.Config) : Label ⊕ m.Config :=
  match m.instruction c.state c.here with
  | .inl o => .inl o
  | .inr (q,w,true) =>
    .inr ⟨q,w :: c.left,c.right.headD none,c.right.tail⟩
  | .inr (q,w,false) =>
    .inr ⟨q,c.left.tail,c.left.headD none,w :: c.right⟩

def run (m : Machine) : ℕ → m.Config → Option Label
  | 0, _ => none
  | n+1, c =>
    match m.step c with
    | .inl o => some o
    | .inr d => m.run n d

end Machine

structure Solution (Γ : Ruleset.{u}) where
  encode : Γ.positions → List Bool
  faithful : Function.Injective encode
  machine : Machine
  coefficient : ℕ
  degree : ℕ
  correct : ∀ g : Γ.positions,
    machine.run (coefficient * (Γ.complexity g + 1) ^ degree) (machine.initial (encode g))
      = some (outcome ⟦g.val⟧)

end Dissertation.Phase2.Games
