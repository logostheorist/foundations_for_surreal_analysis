import SurrealAnalysis.Games.P2GameStrategy

/-! Alternating plays consistent with one player's strategy. A terminal
position is one with no move for the player whose turn it is. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory
universe u

/-- A finite maximal play, recording each successor in order and whether
the player following σ wins. The opponent's moves are unrestricted. -/
inductive Play (p : Side) (σ : Strategy.{u} p) :
    Bool → PGame.{u} → List PGame.{u} → Bool → Prop where
  | lose {g} (empty : IsEmpty (Moves p g)) : Play p σ true g [] false
  | win {g} (empty : IsEmpty (Moves (other p) g)) : Play p σ false g [] true
  | own {g xs b} (m : Nonempty (Moves p g))
      (h : Play p σ false (play p g (σ g m)) xs b) :
      Play p σ true g (play p g (σ g m) :: xs) b
  | opp {g xs b} (i : Moves (other p) g)
      (h : Play p σ true (play (other p) g i) xs b) :
      Play p σ false g (play (other p) g i :: xs) b

variable {p : Side} {σ : Strategy.{u} p} {first : Bool} {g : PGame.{u}}

theorem play_exists (p : Side) (σ : Strategy.{u} p) (first : Bool) (g : PGame.{u}) :
    ∃ xs b, Play p σ first g xs b := by
  induction g using PGame.wf_isOption.induction generalizing first with
  | h g ih =>
    cases first with
    | true =>
      rcases isEmpty_or_nonempty (Moves p g) with e | m
      · exact ⟨_,_,.lose e⟩
      obtain ⟨xs,b,h⟩ := ih _ (play_isOption _ _ (σ g m)) false
      exact ⟨_,b,.own m h⟩
    | false =>
      rcases isEmpty_or_nonempty (Moves (other p) g) with e | m
      · exact ⟨_,_,.win e⟩
      let i := Classical.choice m
      obtain ⟨xs,b,h⟩ := ih _ (play_isOption _ _ i) true
      exact ⟨_,b,.opp i h⟩

def Survives (p : Side) (σ : Strategy.{u} p) (first : Bool) (g : PGame.{u}) : Prop :=
  ∀ xs b, Play p σ first g xs b → b = true

theorem survives_iff : Survives p σ first g ↔ Forces p σ false first g := by
  constructor
  · intro h
    induction g using PGame.wf_isOption.induction generalizing first with
    | h g ih =>
      cases first with
      | true =>
        rcases isEmpty_or_nonempty (Moves p g) with e | m
        · cases h [] false (.lose e)
        exact .own m (ih _ (play_isOption p g (σ g m)) fun _ b k => h _ b (.own m k))
      | false =>
        exact .opp (.inl rfl) fun i =>
          ih _ (play_isOption _ _ i) fun _ b k => h _ b (.opp i k)
  · intro h xs b play
    induction play with
    | lose e =>
      cases h with
      | own m => exact (e.false (Classical.choice m)).elim
      | mis k => cases k
    | win => rfl
    | own _ _ ih =>
      cases h with
      | own _ k => exact ih k
      | mis k => cases k
    | opp i _ ih =>
      cases h with
      | opp _ k => exact ih (k i)

theorem wins_iff_survival :
    Wins p first g ↔ ∃ σ, Survives p σ first g := by
  simp only [Wins,survives_iff]

/-- A player may win without reaching the empty position. When Right
starts in 1, play stops immediately with a Left move still available. -/
theorem one_terminal :
    Wins .left false (1 : PGame.{u}) ∧ Nonempty (Moves .left (1 : PGame.{u})) ∧
    ∀ σ : Strategy.{u} .left, ∀ xs b, Play .left σ false (1 : PGame.{u}) xs b →
      xs = [] ∧ b = true := by
  refine ⟨(wins_iff _ _ _).mpr PGame.zero_lt_one.le,⟨PUnit.unit⟩,?_⟩
  intro σ xs b h
  cases h with
  | win => exact ⟨rfl,rfl⟩
  | opp i => exact isEmptyElim (α := PEmpty) i

end Dissertation.Phase2.Games
