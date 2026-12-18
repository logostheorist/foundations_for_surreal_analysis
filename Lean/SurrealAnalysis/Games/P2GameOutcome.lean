import SurrealAnalysis.Games.P2GameStrategy
import SurrealAnalysis.Games.GameOrder
import SurrealAnalysis.Games.B004

/-! Outcome classes, comparisons with zero and testing in game contexts (§2.1). -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory Side
open scoped PGame
universe u

/-- Left's winning roles, in order (first, second). The product order is
componentwise implication. -/
abbrev Label := Prop × Prop
def N : Label := (True, False)
def P : Label := (False, True)
def L : Label := (True, True)
def R : Label := (False, False)

def outcome (x : Game.{u}) : Label := (¬ x ≤ 0, 0 ≤ x)

theorem outcome_eq_roles (g : PGame.{u}) :
    outcome ⟦g⟧ = (Wins left true g, Wins left false g) := by
  rw [wins_iff, wins_iff]
  rfl

theorem outcome_eq_right_roles (g : PGame.{u}) :
    outcome ⟦g⟧ = (¬ Wins right false g, ¬ Wins right true g) := by
  rw [outcome_eq_roles, determined left true, determined left false]
  rfl

theorem four_labels (o : Label) : o = R ∨ o = N ∨ o = P ∨ o = L := by
  rcases o with ⟨p,q⟩
  by_cases hp : p <;> by_cases hq : q <;> simp [R,N,P,L,hp,hq]

theorem label_order :
    R < N ∧ N < L ∧ R < P ∧ P < L ∧ ¬ N ≤ P ∧ ¬ P ≤ N := by
  simp [R,N,P,L,lt_iff_le_not_le,Prod.le_def]

variable {x y : Game.{u}}

theorem confused_iff : Game.Fuzzy x y ↔ ¬ (y ≤ x ∨ x ≤ y) := by
  induction x using Quotient.inductionOn with
  | _ g =>
    induction y using Quotient.inductionOn with
    | _ h =>
      change (¬ h ≤ g) ∧ (¬ g ≤ h) ↔ ¬ (h ≤ g ∨ g ≤ h)
      exact not_or.symm

theorem outcome_N : outcome x = N ↔ Game.Fuzzy x 0 := by
  rw [confused_iff]
  simp only [outcome,N,Prod.mk.injEq,eq_iff_iff,iff_true,iff_false,not_or,and_comm]

theorem outcome_P : outcome x = P ↔ x = 0 := by
  rw [le_antisymm_iff (a := x) (b := 0)]
  simp only [outcome,P,Prod.mk.injEq,eq_iff_iff,iff_false,iff_true,not_not]

theorem outcome_L : outcome x = L ↔ 0 < x := by
  simp only [outcome,L,Prod.mk.injEq,eq_iff_iff,iff_true,lt_iff_le_not_le,and_comm]

theorem outcome_R : outcome x = R ↔ x < 0 := by
  simp only [outcome,R,Prod.mk.injEq,eq_iff_iff,iff_false,not_not,lt_iff_le_not_le]

theorem fundamental (g : PGame.{u}) :
    ((⟦g⟧ : Game) = 0 ↔ Wins left false g ∧ Wins right false g) ∧
    (0 < (⟦g⟧ : Game) ↔ Wins left true g ∧ Wins left false g) ∧
    ((⟦g⟧ : Game) < 0 ↔ Wins right true g ∧ Wins right false g) ∧
    (Game.Fuzzy ⟦g⟧ 0 ↔ Wins left true g ∧ Wins right true g) := by
  rw [← outcome_P, ← outcome_L, ← outcome_R, ← outcome_N, outcome_eq_roles]
  simp only [P,L,R,N,Prod.mk.injEq,eq_iff_iff,iff_true,iff_false]
  rw [determined left true, determined left false]
  simp only [other,Bool.not_true,Bool.not_false,not_not,and_comm,iff_self, and_self]

theorem outcome_mono (h : x ≤ y) : outcome x ≤ outcome y := by
  exact ⟨fun hn hy => hn (h.trans hy), fun hx => hx.trans h⟩

/-- The context −x suffices to reflect x ≤ y. -/
theorem test_neg (x y : Game.{u}) :
    outcome (x + -x) ≤ outcome (y + -x) ↔ x ≤ y := by
  constructor
  · intro h
    have k : 0 ≤ y + -x := h.2 (show 0 ≤ x + -x by rw [add_neg_cancel])
    exact sub_nonneg.mp (by rwa [sub_eq_add_neg])
  · exact fun h => outcome_mono (add_le_add_right h _)

theorem contexts_le (x y : Game.{u}) :
    x ≤ y ↔ ∀ z, outcome (x + z) ≤ outcome (y + z) :=
  ⟨fun h _ => outcome_mono (add_le_add_right h _), fun t => (test_neg _ _).mp (t (-x))⟩

theorem comparison (g h : PGame.{u}) :
    ((¬ ∃ r, g.moveRight r ≤ h) ∧ (¬ ∃ l, g ≤ h.moveLeft l)) ↔
      ∀ z : Game.{u}, outcome (⟦h⟧ + z) ≤ outcome (⟦g⟧ + z) := by
  rw [← B007.game_ge_iff_no_options, contexts_le]

def SameOn (S : Set Game.{u}) (x y : Game.{u}) : Prop :=
  ∀ z ∈ S, outcome (x + z) = outcome (y + z)

/-- For equality, already one of the two negative contexts suffices. -/
theorem sameOn_iff {S : Set Game.{u}} (hn : -x ∈ S) : SameOn S x y ↔ x = y := by
  constructor
  · intro t
    have hp := (outcome_P.mp ((t _ hn).symm.trans (outcome_P.mpr (add_neg_cancel x))))
    exact (sub_eq_zero.mp (show y - x = 0 by rwa [sub_eq_add_neg])).symm
  · rintro rfl _ _
    rfl

theorem contexts_eq (g h : PGame.{u}) :
    (∀ z : Game.{u}, outcome (⟦g⟧ + z) = outcome (⟦h⟧ + z)) ↔ g ≤ h ∧ h ≤ g := by
  rw [← PGame.equiv_def, PGame.equiv_iff_game_eq, ← sameOn_iff (S := Set.univ)
    (Set.mem_univ _)]
  simp [SameOn]

/-- Counterexample to unconstrained subclass testing, even with an
addition-closed subclass containing zero. -/
theorem restricted_context_counterexample :
    let S : Set Game.{u} := {z | 0 ≤ z}
    (0 : Game.{u}) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
    (1 : Game.{u}) ∈ S ∧ (1 + 1 : Game.{u}) ∈ S ∧
    SameOn S (1 : Game.{u}) (1 + 1) ∧ (1 : Game.{u}) < 1 + 1 := by
  have h : (0 : Game.{u}) < 1 := B004.zero_lt_up.trans B004.up_lt_one
  have k := add_pos h h
  simp only [Set.mem_setOf_eq]
  refine ⟨le_rfl,fun _ hx _ hy => add_nonneg hx hy,h.le,k.le,?_,lt_add_of_pos_right _ h⟩
  intro z hz
  exact (outcome_L.mpr (add_pos_of_pos_of_nonneg h hz)).trans
    (outcome_L.mpr (add_pos_of_pos_of_nonneg k hz)).symm

theorem weak_roles (g : PGame.{u}) :
    ((0 : Game.{u}) ≤ ⟦g⟧ ↔ Wins left false g) ∧
    ((⟦g⟧ : Game.{u}) ≤ 0 ↔ Wins right false g) ∧
    (Game.LF 0 ⟦g⟧ ↔ Wins left true g) ∧
    (Game.LF ⟦g⟧ 0 ↔ Wins right true g) := by
  simp only [wins_iff]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem weak_labels (x : Game.{u}) :
    (0 ≤ x ↔ 0 < x ∨ x = 0) ∧
    (x ≤ 0 ↔ x < 0 ∨ x = 0) ∧
    (Game.LF 0 x ↔ 0 < x ∨ Game.Fuzzy x 0) ∧
    (Game.LF x 0 ↔ x < 0 ∨ Game.Fuzzy x 0) := by
  rw [← Game.not_le,← Game.not_le,confused_iff,lt_iff_le_not_le,
    lt_iff_le_not_le,le_antisymm_iff (a := x) (b := 0)]
  by_cases h : x ≤ 0 <;> by_cases k : 0 ≤ x <;> simp [h,k]

end Dissertation.Phase2.Games
