import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-! Finite partitions by named points, including singleton cells and unbounded cells. -/
namespace Dissertation.ClusterG

variable {A B T : Type*}

section Order
variable [LinearOrder A] [LinearOrder B] {i : A → B}

/-- Identical comparisons at each named point. Equality is a cell in its own right. -/
def Region (i : A → B) (s : Finset A) (x y : B) : Prop :=
  ∀ r ∈ s, (i r < x ↔ i r < y) ∧ (x < i r ↔ y < i r)

def Controlled (i : A → B) (p : B → Prop) : Prop :=
  ∃ s : Finset A, ∀ x y, Region i s x y → (p x ↔ p y)

theorem same_eq {a b c d : B} (l : a < b ↔ c < d) (r : b < a ↔ d < c) :
    a = b ↔ c = d := by
  simp only [le_antisymm_iff, ← not_lt, l, r]

theorem Controlled.both {p q : B → Prop} (hp : Controlled i p) (hq : Controlled i q) :
    Controlled i (fun x => p x ∧ q x) := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  exact ⟨s ∪ t, fun x y h =>
    and_congr (hs x y fun a ha => h a (Finset.mem_union_left t ha))
              (ht x y fun a ha => h a (Finset.mem_union_right s ha))⟩

/-- Boolean basis for one-free-variable quantifier-free matrices with parameters. -/
inductive Form (T : Type*) where
  | lt (p q : T)
  | eq (p q : T)
  | both (p q : Form T)
  | neg (p : Form T)

def Holds (ev : T → B → B) (x : B) : Form T → Prop
  | .lt p q => ev p x < ev q x
  | .eq p q => ev p x = ev q x
  | .both p q => Holds ev x p ∧ Holds ev x q
  | .neg p => ¬ Holds ev x p

theorem controlled_formula {ev : T → B → B}
    (atoms : ∀ p q, Controlled i (fun x => ev p x < ev q x) ∧
      Controlled i (fun x => ev p x = ev q x)) (f : Form T) :
    Controlled i (fun x => Holds ev x f) := by
  induction f with
  | lt p q => exact (atoms p q).1
  | eq p q => exact (atoms p q).2
  | both _ _ hp hq => exact hp.both hq
  | neg _ hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨s, fun x y h => not_congr (hs x y h)⟩

theorem holds_map (hi : StrictMono i) {ea : T → A → A} {eb : T → B → B}
    (he : ∀ p a, eb p (i a) = i (ea p a)) (a : A) (f : Form T) :
    Holds eb (i a) f ↔ Holds ea a f := by
  induction f with
  | lt p q => simp only [Holds, he, hi.lt_iff_lt]
  | eq p q => simp only [Holds, he, hi.injective.eq_iff]
  | both _ _ hp hq => exact and_congr hp hq
  | neg _ hp => exact not_congr hp

end Order

variable [LinearOrderedAddCommGroup A] [LinearOrder B] {i : A → B}

def Interior (A : Type*) [LT A] : Prop := ∀ a b : A, a < b → ∃ c, a < c ∧ c < b

theorem finite_gap (mid : Interior A) {d : A} (hd : 0 < d) (L R : Finset A)
    (sep : ∀ l ∈ L, ∀ r ∈ R, l < r) :
    ∃ c : A, (∀ l ∈ L, l < c) ∧ (∀ r ∈ R, c < r) := by
  by_cases hl : L.Nonempty
  · obtain ⟨l, ll, lm⟩ := L.exists_max_image id hl
    by_cases hr : R.Nonempty
    · obtain ⟨r, rr, rm⟩ := R.exists_min_image id hr
      obtain ⟨c, hc, hc'⟩ := mid l r (sep l ll r rr)
      exact ⟨c, fun a ha => lt_of_le_of_lt (lm a ha) hc,
        fun a ha => lt_of_lt_of_le hc' (rm a ha)⟩
    · exact ⟨l + d, fun a ha => lt_of_le_of_lt (lm a ha) (lt_add_of_pos_right l hd),
        fun a ha => (hr ⟨a, ha⟩).elim⟩
  · by_cases hr : R.Nonempty
    · obtain ⟨r, _, rm⟩ := R.exists_min_image id hr
      exact ⟨r - d, fun a ha => (hl ⟨a, ha⟩).elim,
        fun a ha => lt_of_lt_of_le (sub_lt_self r hd) (rm a ha)⟩
    · exact ⟨0, fun a ha => (hl ⟨a, ha⟩).elim, fun a ha => (hr ⟨a, ha⟩).elim⟩

/-- Reproduce all comparisons simultaneously, using the original point when available. -/
theorem region_witness (hi : StrictMono i) (mid : Interior A) {d : A} (hd : 0 < d)
    (s : Finset A) (b : B) : ∃ a, Region i s b (i a) := by
  by_cases hb : ∃ a, i a = b
  · obtain ⟨a, rfl⟩ := hb
    exact ⟨a, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  let L := s.filter (fun a => i a < b)
  let R := s.filter (fun a => b < i a)
  obtain ⟨c, lc, cr⟩ := finite_gap mid hd L R (fun _ hl _ hr =>
    hi.lt_iff_lt.mp (((Finset.mem_filter.mp hl).2).trans (Finset.mem_filter.mp hr).2))
  refine ⟨c, fun r hr => ?_⟩
  rcases lt_or_gt_of_ne (show i r ≠ b from fun h => hb ⟨r, h⟩) with h | h
  · have h' := hi (lc r (Finset.mem_filter.mpr ⟨hr, h⟩))
    exact ⟨iff_of_true h h', iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge h'.le)⟩
  · have h' := hi (cr r (Finset.mem_filter.mpr ⟨hr, h⟩))
    exact ⟨iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge h'.le), iff_of_true h h'⟩

theorem reflect_formula (hi : StrictMono i) (mid : Interior A) {d : A} (hd : 0 < d)
    {ea : T → A → A} {eb : T → B → B} (he : ∀ p a, eb p (i a) = i (ea p a))
    {f : Form T} (hf : Controlled i (fun x => Holds eb x f))
    {b : B} (hb : Holds eb b f) : ∃ a, Holds ea a f := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨a, ha⟩ := region_witness hi mid hd s b
  exact ⟨a, (holds_map hi he a f).mp ((hs _ _ ha).mp hb)⟩

end Dissertation.ClusterG
