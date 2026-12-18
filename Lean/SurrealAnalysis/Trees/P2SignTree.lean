import SurrealAnalysis.Trees.P2SignSequence
import SurrealAnalysis.Cuts.BirthdayCuts

/-! The tree definitions in the Background and their interpretation on
surreal numbers. Universe u is used for birthdays, the order types of
chains and the two sides in the completeness test. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045.Address
open Dissertation.B025 (Extends Separated small_value stage_small)
open Dissertation.B060 (length)
open Dissertation.SurdReview (Prior prior_shorter Sides Presents Between canonical canonical_presents)
open Ordinal

/-- A strict partial order equipped with a small ordinal indexing the
predecessors at each point in order. -/
structure Tree (X : Type (u+1)) where
  before : X → X → Prop
  irrefl : ∀ x, ¬before x x
  trans : ∀ {x y z}, before x y → before y z → before x z
  rank : X → Ordinal.{u}
  index : ∀ y, (fun a b : {x // before x y} => before a.val b.val) ≃r
    (fun i j : Set.Iio (rank y) => i < j)

namespace Tree
variable {X : Type (u+1)} (T : Tree X)

def level (α : Ordinal.{u}) := {x | T.rank x = α}

def Root (x : X) := x ∈ T.level 0

def Immediate (x y : X) := T.before x y ∧ T.rank y = T.rank x + 1

def Chain {β : Ordinal.{u}} (f : Set.Iio β → X) : Prop :=
  ∀ ⦃i j⦄, i < j → T.before (f i) (f j)

def ChainImmediate {β : Ordinal.{u}} (f : Set.Iio β → X) (y : X) :=
  (∀ i, T.before (f i) y) ∧
    T.rank y = sInf {γ | ∀ i, T.rank (f i) < γ}

def Full :=
  (∀ x, ∃ a b, a ≠ b ∧ ∀ y, T.Immediate x y ↔ y = a ∨ y = b) ∧
  ∀ β : Ordinal.{u}, β = 0 ∨ Order.IsSuccLimit β →
    ∀ f : Set.Iio β → X, T.Chain f → ∃ y, T.ChainImmediate f y

def Incomparable (x y : X) := x ≠ y ∧ ¬ T.before x y ∧ ¬ T.before y x

def Lexicographic [LinearOrder X] : Prop :=
  ∀ x y, T.Incomparable x y ↔ ∃ z, T.before z x ∧ T.before z y ∧
    (x < z ∧ z < y ∨ y < z ∧ z < x)

def Complete [LinearOrder X] : Prop :=
  T.Lexicographic ∧ ∀ L R : Set X, Small.{u} L → Small.{u} R →
    (∀ l ∈ L, ∀ r ∈ R, l < r) → ∃ y, (∀ l ∈ L, l < y) ∧ ∀ r ∈ R, y < r

def Initial (A : Set X) : Prop :=
  ∀ y ∈ A, {x ∈ A | T.before x y} = {x | T.before x y}

theorem initial_iff (A : Set X) :
    T.Initial A ↔ ∀ y ∈ A, ∀ x, T.before x y → x ∈ A := by
  constructor
  · intro h y hy x hx
    have p : x ∈ {x ∈ A | T.before x y} := by rw [h y hy]; exact hx
    exact p.1
  · intro h y hy
    exact Set.ext fun x => ⟨fun a => a.2, fun a => ⟨h y hy x a,a⟩⟩

end Tree

def signTree : Tree Surreal.{u} where
  before := Prior
  irrefl := fun _ h => h.2 rfl
  trans := fun h k => prior_iff.mpr
    ⟨extends_trans h.1 k.1, (prior_shorter h).trans (prior_shorter k)⟩
  rank := length
  index := predecessorIso

theorem root_iff (x : Surreal.{u}) : signTree.Root x ↔ x = 0 := length_eq_zero_iff

theorem initial_truncation (α : Ordinal.{u}) :
    signTree.Initial {x | length x < α} := by
  apply (signTree.initial_iff _).mpr
  intro y hy x h
  exact (prior_shorter h).trans hy

/-- Existential reading of the cut characterization. For a fixed arbitrary
presentation only the implication from shared realization to extension
is used. The converse takes the canonical sets of proper predecessors. -/
theorem prior_iff_presented {x y : Surreal.{u}} :
    Prior x y ↔ x ≠ y ∧ ∃ A : Sides.{u},
      Small.{u} A.L ∧ Small.{u} A.R ∧ Presents A x ∧ Between A y := by
  constructor
  · intro h
    exact ⟨h.2,canonical x,stage_small _ (length x) (fun _ t => prior_shorter t.1),
      stage_small _ (length x) (fun _ t => prior_shorter t.1),canonical_presents x,
      Dissertation.B025.canonical_interval.mpr h.1⟩
  · rintro ⟨h,A,_,_,p,b⟩
    exact ⟨Dissertation.B025.simplest p b,h⟩

/-- Attach one sign at the new last position. -/
def child (x : Surreal.{u}) (b : Bool) : Surreal.{u} :=
  realize ⟨length x + 1, fun i => if i.val < length x then (word x).plus i.val else b⟩

@[simp] theorem length_child (x : Surreal.{u}) (b : Bool) :
    length (child x b) = length x + 1 := length_realize _

theorem child_sign (x : Surreal.{u}) (b : Bool) (i : Ordinal.{u}) (hi : i ≤ length x) :
    (word (child x b)).plus i = if i < length x then (word x).plus i else b :=
  realize_sign ⟨length x + 1, fun j => if j.val < length x then (word x).plus j.val else b⟩
    i (Order.lt_succ_iff.mpr hi)

@[simp] theorem last_sign (x : Surreal.{u}) (b : Bool) :
    (word (child x b)).plus (length x) = b := by
  rw [child_sign x b _ le_rfl, if_neg (lt_irrefl _)]

theorem child_immediate (x : Surreal.{u}) (b : Bool) : signTree.Immediate x (child x b) := by
  have lt : length x < length (child x b) := by rw [length_child]; exact Order.lt_succ _
  refine ⟨prior_iff.mpr ⟨⟨lt.le,?_⟩,lt⟩,length_child x b⟩
  intro i hi
  rw [child_sign x b _ hi.le, if_pos (show i < length x from hi)]

theorem recover_child {x y : Surreal.{u}} (h : signTree.Immediate x y) :
    y = child x ((word y).plus (length x)) := by
  have e : length y = length x + 1 := h.2
  have eq : length y = length (child x ((word y).plus (length x))) :=
    e.trans (length_child _ _).symm
  refine prefix_unique ⟨eq.le,?_⟩ (extends_refl _) eq
  intro i hi
  have l := Order.lt_succ_iff.mp (hi.trans_eq e)
  rw [child_sign _ _ _ l]
  rcases l.eq_or_lt with rfl | lt
  · simp
  · exact (h.1.1.2 i lt).symm.trans (if_pos lt).symm

theorem exactly_two (x : Surreal.{u}) :
    child x false ≠ child x true ∧
    ∀ y, signTree.Immediate x y ↔ y = child x false ∨ y = child x true := by
  constructor
  · intro eq
    have h := last_sign x false
    rw [eq, last_sign] at h
    contradiction
  intro y
  constructor
  · intro h
    have recov := recover_child h
    cases e : (word y).plus (length x)
    · exact Or.inl (by rwa [e] at recov)
    · exact Or.inr (by rwa [e] at recov)
  · rintro (rfl|rfl) <;> exact child_immediate _ _

end Dissertation.Phase2.Signs
