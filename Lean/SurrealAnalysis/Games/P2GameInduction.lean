import SurrealAnalysis.Games.P2GameStrategy

/-! The descending game condition on a system of positions, Conway
induction on tuples, and the moves in a finite disjunctive sum. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory Ordinal
open scoped NaturalOps
universe u v

section Relations

variable {X : Type v} (r : X → X → Prop)

/-- The option relation points from a child to its parent. -/
def DescendingGameCondition : Prop :=
  ∀ f : ℕ → X, ¬ ∀ n, r (f (n+1)) (f n)

theorem dgc_iff : DescendingGameCondition r ↔ WellFounded r := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    by_contra hx
    have next : ∀ a : {y // ¬ Acc r y}, ∃ b : {y // ¬ Acc r y}, r b.val a.val := by
      intro a
      by_contra ha
      exact a.property (.intro _ fun b hba => by
        by_contra hb
        exact ha ⟨⟨b,hb⟩,hba⟩)
    choose step hstep using next
    apply h (fun n => (step^[n] ⟨x,hx⟩).val)
    intro n
    rw [Function.iterate_succ']
    exact hstep _
  · intro h f hf
    have all : ∀ x : X, ∀ n : ℕ, f n ≠ x := by
      intro x
      induction x using h.induction with
      | h x ih =>
        rintro n rfl
        exact ih _ (hf n) (n+1) rfl
    exact all _ 0 rfl

/-- This also gives the converse, taking accessibility as the predicate. -/
theorem dgc_iff_induction :
    DescendingGameCondition r ↔
      ∀ Q : X → Prop, (∀ x, (∀ y, r y x → Q y) → Q x) → ∀ x, Q x := by
  rw [dgc_iff]
  exact ⟨fun w _ step x => w.induction x step,
    fun h => ⟨h (Acc r) fun x ih => .intro x ih⟩⟩

end Relations

/-- Construct the form of each position, with arbitrary set branching. -/
structure Arena (X : Type u) where
  left : X → Set X
  right : X → Set X
  dgc : DescendingGameCondition (fun y x => y ∈ left x ∨ y ∈ right x)

namespace Arena
variable {X : Type u} (a : Arena X)

def unfoldAt : X → PGame.{u} :=
  ((dgc_iff _).mp a.dgc).fix fun x rec =>
    .mk (a.left x) (a.right x) (fun y => rec y.val (.inl y.property))
      (fun y => rec y.val (.inr y.property))

theorem unfoldAt_eq (x : X) :
    a.unfoldAt x = .mk (a.left x) (a.right x) (fun y => a.unfoldAt y.val)
      (fun y => a.unfoldAt y.val) := by
  unfold unfoldAt
  rw [WellFounded.fix_eq]

end Arena

section Tuples
variable {n : ℕ}

/-- At each step change exactly one component to a legal option. -/
def TupleOption (x y : Fin n → PGame.{u}) : Prop :=
  ∃ i, PGame.IsOption (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

def mass : ∀ {n : ℕ}, (Fin n → PGame.{u}) → Ordinal.{u}
  | 0, _ => 0
  | _+1, x => (x 0).birthday ♯ mass (Fin.tail x)

theorem mass_lt {x y : Fin n → PGame.{u}} (h : TupleOption x y) : mass x < mass y := by
  induction n with
  | zero => exact Fin.elim0 h.choose
  | succ n ih =>
    obtain ⟨i,m,k⟩ := h
    rw [mass, mass]
    cases i using Fin.cases with
    | zero =>
      have t : Fin.tail x = Fin.tail y := funext fun j => k _ j.succ_ne_zero
      rw [t]
      apply nadd_lt_nadd_right
      have opt {v w : PGame.{u}} (h : PGame.IsOption v w) : v.birthday < w.birthday := by
        cases h with
        | moveLeft i => exact PGame.birthday_moveLeft_lt i
        | moveRight j => exact PGame.birthday_moveRight_lt j
      exact opt m
    | succ i =>
      rw [k 0 (Ne.symm i.succ_ne_zero)]
      exact nadd_lt_nadd_left (ih ⟨i,m,fun j hj => k _ (fun e => hj (Fin.succ_injective _ e))⟩) _

theorem tuple_wf (n : ℕ) : WellFounded (@TupleOption.{u} n) :=
  (InvImage.wf (@mass.{u} n) wellFounded_lt).mono fun _ _ h => mass_lt h

theorem conway_induction (Q : (Fin n → PGame.{u}) → Prop)
    (step : ∀ x, (∀ y, TupleOption y x → Q y) → Q x) (x) : Q x :=
  (tuple_wf n).induction x step

end Tuples

def total : List PGame.{u} → PGame.{u}
  | [] => 0
  | x :: xs => x + total xs

/-- Alter a single coordinate and retain the other components literally. -/
inductive Change (p : Side) : List PGame.{u} → List PGame.{u} → Prop where
  | head {x xs} (i : Moves p x) : Change p (x :: xs) (play p x i :: xs)
  | tail (x) {xs ys} (h : Change p xs ys) : Change p (x :: xs) (x :: ys)

theorem total_move {p : Side} {xs ys : List PGame.{u}} (h : Change p xs ys) :
    ∃ i, play p (total xs) i = total ys := by
  induction h with
  | @head x xs i =>
    cases p
    · exact ⟨_, PGame.add_moveLeft_inl (total xs) i⟩
    · exact ⟨_, PGame.add_moveRight_inl (total xs) i⟩
  | @tail x xs ys _ ih =>
    obtain ⟨i,r⟩ := ih
    rw [total,total,← r]
    cases p
    · exact ⟨_, PGame.add_moveLeft_inr x i⟩
    · exact ⟨_, PGame.add_moveRight_inr x i⟩

theorem move_total (p : Side) (xs : List PGame.{u}) (i : Moves p (total xs)) :
    ∃ ys, Change p xs ys ∧ play p (total xs) i = total ys := by
  induction xs with
  | nil =>
    cases p <;> exact isEmptyElim (α := PEmpty) i
  | cons x xs ih =>
    cases p
    · change ∃ ys, Change .left (x :: xs) ys ∧ (x + total xs).moveLeft i = total ys
      apply PGame.leftMoves_add_cases i
      · exact fun j => ⟨_, Change.head (p := .left) (x := x) (xs := xs) j, PGame.add_moveLeft_inl (total xs) j⟩
      · intro j
        obtain ⟨ys,h,k⟩ := ih j
        exact ⟨_, .tail x h, (PGame.add_moveLeft_inr x j).trans (congrArg (x + ·) k)⟩
    · change ∃ ys, Change .right (x :: xs) ys ∧ (x + total xs).moveRight i = total ys
      apply PGame.rightMoves_add_cases i
      · exact fun j => ⟨_, Change.head (p := .right) (x := x) (xs := xs) j, PGame.add_moveRight_inl (total xs) j⟩
      · intro j
        obtain ⟨ys,h,k⟩ := ih j
        exact ⟨_, .tail x h, (PGame.add_moveRight_inr x j).trans (congrArg (x + ·) k)⟩

end Dissertation.Phase2.Games
