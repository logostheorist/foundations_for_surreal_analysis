import Mathlib.Data.Set.Basic
import Mathlib.Order.BoundedOrder

/-!
Cuesta–Dutari completion at one set stage. A cut is an exhaustive pair,
including both endpoint cases. Old points and inserted cuts keep distinct tags.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta

structure Cut (X : Type u) [LinearOrder X] where
  L : Set X
  R : Set X
  cover : ∀ x, x ∈ L ∨ x ∈ R
  sep : ∀ {x y}, x ∈ L → y ∈ R → x < y

variable {X : Type u} [LinearOrder X]

namespace Cut
theorem exhaustive (c : Cut X) : c.L ∪ c.R = Set.univ :=
  Set.eq_univ_of_forall c.cover

theorem disjoint (c : Cut X) : Disjoint c.L c.R :=
  Set.disjoint_left.mpr fun _ hl hr => lt_irrefl _ (c.sep hl hr)

theorem mem_right (c : Cut X) (x : X) : x ∈ c.R ↔ x ∉ c.L :=
  ⟨fun hr hl => lt_irrefl _ (c.sep hl hr), (c.cover x).resolve_left⟩

@[ext] theorem ext {c d : Cut X} (e : c.L = d.L) : c = d := by
  have r : c.R = d.R := Set.ext fun x => by rw [mem_right, mem_right, e]
  cases c
  cases d
  congr

theorem lower (c : Cut X) {x y : X} (h : x ≤ y) (hy : y ∈ c.L) : x ∈ c.L :=
  (c.cover x).resolve_right fun hx => not_lt_of_ge h (c.sep hy hx)

theorem upper (c : Cut X) {x y : X} (h : x ≤ y) (hx : x ∈ c.R) : y ∈ c.R :=
  (c.cover y).resolve_left fun hy => not_lt_of_ge h (c.sep hy hx)

theorem comparable (c d : Cut X) : c.L ⊆ d.L ∨ d.L ⊆ c.L := by
  by_cases h : c.L ⊆ d.L
  · exact Or.inl h
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp h
  exact Or.inr fun _ hy => c.lower (d.sep hy ((d.mem_right x).mpr hn)).le hx

def first (X : Type u) [LinearOrder X] : Cut X where
  L := ∅
  R := Set.univ
  cover _ := Or.inr trivial
  sep h _ := False.elim h

def last (X : Type u) [LinearOrder X] : Cut X where
  L := Set.univ
  R := ∅
  cover _ := Or.inl trivial
  sep _ h := False.elim h

instance populated : Inhabited (Cut X) := ⟨first X⟩

theorem empty_unique [IsEmpty X] (c d : Cut X) : c = d :=
  ext (Set.ext fun x => isEmptyElim x)

def after (x : X) : Cut X where
  L := {t | t ≤ x}
  R := {t | x < t}
  cover t := le_or_gt t x
  sep := fun h k => lt_of_le_of_lt h k

end Cut

inductive Completion (X : Type u) [LinearOrder X] where
  | old (x : X)
  | fresh (c : Cut X)

open Completion

private def cmpLE : Completion X → Completion X → Prop
  | old x, old y => x ≤ y
  | old x, fresh c => x ∈ c.L
  | fresh c, old y => y ∈ c.R
  | fresh c, fresh d => c.L ⊆ d.L

private theorem cmp_trans (a b c : Completion X) :
    cmpLE a b → cmpLE b c → cmpLE a c := by
  cases a <;> cases b <;> cases c <;> simp only [cmpLE]
  · exact le_trans
  · exact Cut.lower _
  · exact fun hx hy => (Cut.sep _ hx hy).le
  · exact fun hx h => h hx
  · exact fun hx h => Cut.upper _ h hx
  · exact fun hx hy _ hz => Cut.lower _ (Cut.sep _ hz hx).le hy
  · intro h hx
    rw [Cut.mem_right] at hx ⊢
    exact fun hy => hx (h hy)
  · exact Set.Subset.trans

instance completionOrder : LinearOrder (Completion X) where
  le := cmpLE
  le_refl a := by cases a <;> simp [cmpLE]
  le_trans := cmp_trans
  le_antisymm a b := by
    cases a <;> cases b <;> simp only [cmpLE]
    · exact fun h k => congrArg old (le_antisymm h k)
    · exact fun h k => (lt_irrefl _ (Cut.sep _ h k)).elim
    · exact fun h k => (lt_irrefl _ (Cut.sep _ k h)).elim
    · exact fun h k => congrArg fresh (Cut.ext (Set.Subset.antisymm h k))
  le_total a b := by
    cases a <;> cases b <;> simp only [cmpLE]
    · exact le_total _ _
    · exact Cut.cover _ _
    · exact (Cut.cover _ _).symm
    · exact Cut.comparable _ _
  decidableLE := Classical.decRel _

@[simp] theorem old_lt_old {x y : X} : old x < old y ↔ x < y := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le (a := x)]
  rfl

@[simp] theorem old_lt_fresh {x : X} {c : Cut X} : old x < fresh c ↔ x ∈ c.L := by
  rw [lt_iff_le_not_le]
  exact ⟨And.left, fun h => ⟨h, fun k => lt_irrefl _ (c.sep h k)⟩⟩

@[simp] theorem fresh_lt_old {x : X} {c : Cut X} : fresh c < old x ↔ x ∈ c.R := by
  rw [lt_iff_le_not_le]
  exact ⟨And.left, fun h => ⟨h, fun k => lt_irrefl _ (c.sep k h)⟩⟩

@[simp] theorem fresh_lt_fresh {c d : Cut X} : fresh c < fresh d ↔ c.L ⊂ d.L := by
  rw [lt_iff_le_not_le]
  rfl

instance endpoints : BoundedOrder (Completion X) where
  bot := fresh (Cut.first X)
  top := fresh (Cut.last X)
  bot_le a := by
    cases a with
    | old _ => exact trivial
    | fresh c => exact Set.empty_subset c.L
  le_top a := by
    cases a with
    | old _ => exact trivial
    | fresh c => exact Set.subset_univ c.L

theorem endpoint_bounds (a : Completion X) :
    fresh (Cut.first X) ≤ a ∧ a ≤ fresh (Cut.last X) :=
  ⟨bot_le, le_top⟩

theorem brackets (x : X) :
    fresh (Cut.first X) < old x ∧ old x < fresh (Cut.last X) :=
  ⟨fresh_lt_old.mpr trivial, old_lt_fresh.mpr trivial⟩

theorem endpoints_coincide [IsEmpty X] :
    (⊥ : Completion X) = ⊤ := congrArg fresh (Cut.empty_unique _ _)

theorem cut_between {x y : X} (h : x < y) :
    ∃ c : Cut X, old x < fresh c ∧ fresh c < old y :=
  ⟨Cut.after x, old_lt_fresh.mpr le_rfl, fresh_lt_old.mpr h⟩

theorem point_between {c d : Cut X} (h : fresh c < fresh d) :
    ∃ x : X, fresh c < old x ∧ old x < fresh d := by
  obtain ⟨x,hx,hn⟩ := Set.exists_of_ssubset (fresh_lt_fresh.mp h)
  exact ⟨x, fresh_lt_old.mpr ((c.mem_right x).mpr hn), old_lt_fresh.mpr hx⟩

end Dissertation.Phase2.Cuesta
