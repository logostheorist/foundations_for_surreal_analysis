import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Ring.Basic

/-! The finite-sample test after Theorem 54. X is the open interval.
An endpoint partition is encoded by its finite set of cuts: every
pair failing the common strict sign test must meet a cut, endpoints
included. The separation hypothesis is the bounded cut property of
the chosen completion, including the two outer endpoints. -/
namespace Dissertation.Phase2.Samples
open scoped Classical
variable {X C : Type*} [LinearOrder X] [LinearOrder C]
variable (bad : X → X → Prop) (e : X → C)

inductive Sample : X → ℕ → Prop
  | start (x : X) : Sample x 0
  | append {x y : X} {k : ℕ} : Sample x k → x < y →
      Sample y (k + if bad x y then 1 else 0)

def Bounded := ∃ N : ℕ, ∀ x k, Sample bad x k → k ≤ N

def Hits (s : Finset C) := ∀ x y, x < y → bad x y →
  ∃ c ∈ s, e x ≤ c ∧ c ≤ e y

private def weight (s : Finset C) (x : X) :=
  (s.filter (· < e x)).card + (s.filter (· ≤ e x)).card

theorem count_bound (he : StrictMono e) (s : Finset C) (hs : Hits bad e s)
    {x : X} {k : ℕ} (h : Sample bad x k) : k ≤ 2*s.card := by
  have key : k ≤ weight e s x := by
    induction h with
    | start => exact Nat.zero_le _
    | @append x y k _ xy ih =>
      have a : s.filter (· < e x) ⊆ s.filter (· < e y) := by
        intro c hc
        obtain ⟨u,v⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨u,v.trans (he xy)⟩
      have b : s.filter (· ≤ e x) ⊆ s.filter (· ≤ e y) := by
        intro c hc
        obtain ⟨u,v⟩ := Finset.mem_filter.mp hc
        exact Finset.mem_filter.mpr ⟨u,v.trans (he xy).le⟩
      have m := Finset.card_le_card a
      have n := Finset.card_le_card b
      unfold weight at *
      split
      · next h =>
          obtain ⟨c,hc,l,r⟩ := hs x y xy h
          rcases l.eq_or_lt with eq|lt
          · have t := Finset.card_lt_card ((Finset.ssubset_iff_of_subset a).mpr
              ⟨c,Finset.mem_filter.mpr ⟨hc,eq ▸ he xy⟩,
                fun h => not_lt.mpr l (Finset.mem_filter.mp h).2⟩)
            omega
          · have t := Finset.card_lt_card ((Finset.ssubset_iff_of_subset b).mpr
              ⟨c,Finset.mem_filter.mpr ⟨hc,r⟩,fun h => lt.not_le (Finset.mem_filter.mp h).2⟩)
            omega
      · omega
  unfold weight at key
  have := Finset.card_filter_le s (· < e x)
  have := Finset.card_filter_le s (· ≤ e x)
  omega

def Separates := ∀ P : X → Prop, (∀ x y, P x → ¬P y → x < y) →
  ∃ c : C, (∀ x, P x → e x ≤ c) ∧ (∀ y, ¬P y → c ≤ e y)

theorem criterion (he : StrictMono e) (hc : Separates e) :
    Bounded bad ↔ ∃ s : Finset C, Hits bad e s := by
  constructor
  · rintro ⟨N,h⟩
    let k := fun x => Nat.findGreatest (Sample bad x) N
    have attained (x : X) : Sample bad x (k x) :=
      Nat.findGreatest_spec (Nat.zero_le _) (.start x)
    have bump {x y : X} (xy : x < y) : k x + (if bad x y then 1 else 0) ≤ k y :=
      Nat.le_findGreatest (h y _ (.append (attained x) xy)) (.append (attained x) xy)
    have mono : Monotone k := by
      intro x y xy
      rcases xy.eq_or_lt with rfl|t
      · exact le_rfl
      · exact (Nat.le_add_right _ _).trans (bump t)
    have sep (i : ℕ) := hc (fun x => k x ≤ i)
      (fun x y a b => lt_of_not_ge fun r => b ((mono r).trans a))
    choose c l r using sep
    refine ⟨(Finset.range N).image c,fun x y xy t => ?_⟩
    have p := bump xy
    rw [if_pos t] at p
    exact ⟨c (k x),Finset.mem_image.mpr ⟨k x,Finset.mem_range.mpr
      (p.trans (h y _ (attained y))),rfl⟩,l _ x le_rfl,r _ y (Nat.not_le.mpr p)⟩
  · rintro ⟨s,hs⟩
    exact ⟨2*s.card,fun _ _ h => count_bound bad e he s hs h⟩

theorem strict_sign {K : Type*} [LinearOrderedRing K] (a b d : K) :
    ¬ (a-d)*(b-d) ≤ 0 ↔ (d < a ∧ d < b) ∨ (a < d ∧ b < d) := by
  rw [not_le,mul_pos_iff]
  simp only [sub_pos,sub_neg]

/-- Within every open cell all pairs have the same strict sign.
On a dense interval this also excludes a singleton zero inside a cell. -/
theorem strict_partition {K : Type*} [LinearOrderedRing K] (g : X → K) (d : K)
    (he : StrictMono e) (hc : Separates e) :
    Bounded (fun x y => (g x-d)*(g y-d) ≤ 0) ↔
    ∃ s : Finset C, ∀ x y, x < y → (∀ c ∈ s, ¬ (e x ≤ c ∧ c ≤ e y)) →
      (d < g x ∧ d < g y) ∨ (g x < d ∧ g y < d) := by
  rw [criterion _ e he hc]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,fun x y xy gap => (strict_sign _ _ _).mp fun bad => ?_⟩
    obtain ⟨c,m,h⟩ := hs x y xy bad
    exact gap c m h
  · rintro ⟨s,hs⟩
    refine ⟨s,fun x y xy bad => ?_⟩
    by_contra! gap
    apply (strict_sign _ _ _).mpr _ bad
    exact hs x y xy (fun c m h => (gap c m h.1).not_le h.2)

end Dissertation.Phase2.Samples
