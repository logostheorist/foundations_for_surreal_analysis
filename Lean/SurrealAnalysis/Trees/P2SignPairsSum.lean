import SurrealAnalysis.Trees.P2SignPairsCount

/-! Ordinal block lengths, their ordinary transfinite sums and reconstruction.
The endpoint at the pair count is a zero pair, so the displayed inclusive
sum and the sum just over nonempty pairs agree. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Ordinal Order Pairs

def ordinalSum (f : Ordinal.{u} → Ordinal.{u}) (i : Ordinal.{u}) :=
  limitRecOn (C := fun _ => Ordinal.{u}) i 0 (fun j t => t + f j)
    (fun d _ h => ⨆ j : Set.Iio d, h j j.property)

variable (f : Ordinal.{u} → Ordinal.{u}) (x : Surreal.{u}) (i : Ordinal.{u})

@[simp] theorem sum_zero : ordinalSum f 0 = 0 := by rw [ordinalSum, limitRecOn_zero]

theorem sum_succ : ordinalSum f (succ i) = ordinalSum f i + f i := by
  rw [ordinalSum, limitRecOn_succ]; rfl

theorem sum_limit (h : i.IsLimit) : ordinalSum f i = ⨆ j : Set.Iio i, ordinalSum f j := by
  rw [ordinalSum, limitRecOn_limit _ _ _ _ h]; rfl

def alpha := middle (word x) i - start (word x) i

def beta := start (word x) (succ i) - middle (word x) i

def gamma := ordinalSum (alpha x) (succ i)

def width := alpha x i + beta x i

theorem middle_eq : middle (word x) i = start (word x) i + alpha x i :=
  (Ordinal.add_sub_cancel_of_le (begin_le_mid _ _)).symm

theorem end_eq : start (word x) (succ i) = middle (word x) i + beta x i :=
  (Ordinal.add_sub_cancel_of_le (mid_le_end _ _)).symm

theorem offset_eq : ordinalSum (width x) i = start (word x) i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ j ih =>
    rw [sum_succ, ih, width, ← add_assoc, ← middle_eq, ← end_eq]
  | H₃ j l ih =>
    rw [sum_limit _ _ l, start_limit _ l]
    exact iSup_congr fun k => ih k k.property

theorem length_sum : length x = ordinalSum (width x) (phi x) := by
  rw [offset_eq, phi, ← size_eq_count, start_size]; rfl

theorem length_sum_inclusive : length x = ordinalSum (width x) (succ (phi x)) := by
  rw [offset_eq, phi, ← size_eq_count]
  exact le_antisymm ((start_size _).symm.trans_le (start_mono _ (le_succ _))) (start_le _ _)

variable {i}

theorem zero_padding (l : phi x ≤ i) : alpha x i = 0 ∧ beta x i = 0 := by
  have e : (word x).len ≤ start (word x) i :=
    (start_size _).symm.trans_le (start_mono _ ((size_eq_count _).le.trans l))
  exact ⟨Ordinal.sub_eq_zero_iff_le.mpr
    (((mid_le_end _ _).trans (start_le _ _)).trans e),
    Ordinal.sub_eq_zero_iff_le.mpr ((start_le _ _).trans (e.trans (begin_le_mid _ _)))⟩

theorem alpha_zero (l : i < phi x) (h : alpha x i = 0) : i = 0 ∨ i.IsLimit := by
  rcases zero_or_succ_or_limit i with e|⟨j,rfl⟩|e
  · exact .inl e
  · have t := (active _).mp (l.trans_eq (size_eq_count (word x)).symm)
    have z := Ordinal.sub_eq_zero_iff_le.mp h
    have m := mid_minus _ (z.trans_lt t)
    rw [z.antisymm (begin_le_mid _ _),end_plus _ t] at m
    contradiction
  · exact .inr e

theorem beta_zero (h : beta x i = 0) : phi x ≤ succ i := by
  apply le_of_not_gt
  intro l
  have t := (active _).mp (l.trans_eq (size_eq_count (word x)).symm)
  exact (mid_lt_end _ ((mid_le_end _ _).trans_lt t)).not_le (Ordinal.sub_eq_zero_iff_le.mp h)

theorem beta_zero_last (l : i < phi x) (h : beta x i = 0) : succ i = phi x :=
  (succ_le_iff.mpr l).antisymm (beta_zero x h)

def ZeroTail (a : Ordinal.{u} → Ordinal.{u}) (i : Ordinal.{u}) :=
  ∃ j ≤ i, ∀ k ≥ j, a k = 0

theorem alpha_zero_cases (h : alpha x i = 0) :
    i = 0 ∨ i.IsLimit ∨ ZeroTail (alpha x) i := by
  rcases lt_or_ge i (phi x) with l|l
  · exact (alpha_zero x l h).imp_right Or.inl
  exact .inr (.inr ⟨_,l,fun _ k => (zero_padding x k).1⟩)

theorem beta_zero_iff : beta x i = 0 ↔ ZeroTail (beta x) i := by
  constructor
  · intro h
    refine ⟨i,le_rfl,?_⟩
    intro k hk
    rcases hk.eq_or_lt with e|l
    · exact e ▸ h
    exact (zero_padding x ((beta_zero x h).trans (succ_le_iff.mpr l))).2
  · rintro ⟨_,h,k⟩
    exact k _ h

theorem pair_active : i < phi x ↔ alpha x i ≠ 0 ∨ beta x i ≠ 0 := by
  constructor
  · intro l
    by_contra! h
    have t := (active _).mp (l.trans_eq (size_eq_count (word x)).symm)
    exact (advances _ t).not_le ((Ordinal.sub_eq_zero_iff_le.mp h.2).trans
      (Ordinal.sub_eq_zero_iff_le.mp h.1))
  · intro h
    exact lt_of_not_ge fun l => h.elim (fun a => a (zero_padding x l).1)
      (fun b => b (zero_padding x l).2)

open scoped Classical in
/-- Concatenate ordinally many plus/minus pairs of the indicated lengths.
Positions in the plus part of any pair carry true. -/
def joinPairs (a b : Ordinal.{u} → Ordinal.{u}) (n : Ordinal.{u}) : Surreal.{u} :=
  let s := ordinalSum (fun i => a i + b i)
  realize ⟨s n,fun k => decide (∃ i < n, s i ≤ k.val ∧ k.val < s i + a i)⟩

theorem length_joinPairs (a b : Ordinal.{u} → Ordinal.{u}) (n : Ordinal.{u}) :
    length (joinPairs a b n) = ordinalSum (fun i => a i + b i) n :=
  length_realize _

theorem plus_iff {k : Ordinal.{u}} (h : k < length x) :
    (word x).plus k = true ↔
    ∃ i < phi x, ordinalSum (width x) i ≤ k ∧ k < ordinalSum (width x) i + alpha x i := by
  simp_rw [offset_eq, ← middle_eq]
  constructor
  · intro e
    obtain ⟨i,⟨hi,l,r⟩,_⟩ := pair_of_position (word x) h
    refine ⟨i,hi,l,lt_of_not_ge fun g => ?_⟩
    rw [negative_run _ g r] at e
    contradiction
  · rintro ⟨i,_,l,r⟩
    exact positive_run _ l r

theorem reconstruction : joinPairs (alpha x) (beta x) (phi x) = x := by
  have eq : length (joinPairs (alpha x) (beta x) (phi x)) = length x :=
    (length_joinPairs _ _ _).trans (length_sum x).symm
  refine prefix_unique ⟨eq.le,?_⟩ (extends_refl _) eq
  intro k h
  have l := h.trans_eq eq
  let s := ordinalSum (width x)
  let a : Sequence := ⟨s (phi x),fun j =>
    @decide (∃ i < phi x, s i ≤ j.val ∧ j.val < s i + alpha x i) (Classical.propDecidable _)⟩
  change (word (realize a)).plus k = (word x).plus k
  rw [realize_sign a k (l.trans_eq (length_sum x)), Bool.eq_iff_iff, plus_iff x l]
  classical
  exact decide_eq_true_eq.to_iff

end Dissertation.Phase2.Signs
