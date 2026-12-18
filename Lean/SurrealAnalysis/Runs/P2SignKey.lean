import SurrealAnalysis.Pairs.P2SignPairsCompare
import SurrealAnalysis.Runs.P2SignBlocks
import SurrealAnalysis.Ordinals.OmegaMap

/-! Ordinally many words can be joined. Cutting the measured blocks of a
normal form back out and rejoining recovers the original number. Identifying
each of those pieces as a reduced monomial needs a separate sign theorem. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 (nu)
open Dissertation.B060 (length)
open Dissertation.SurdReview (omegaMap)
open Ordinal Order

variable {n i j k : Ordinal.{u}}

theorem in_sum (f : Ordinal.{u} → Ordinal.{u}) (h : k < ordinalSum f n) :
    ∃ i < n, ∃ j < f i, k = ordinalSum f i + j := by
  induction n using Ordinal.limitRecOn with
  | H₁ => rw [sum_zero] at h; exact False.elim (h.not_le (Ordinal.zero_le k))
  | H₂ i ih =>
    rw [sum_succ] at h
    rcases lt_or_ge k (ordinalSum f i) with l|l
    · obtain ⟨a,b,c⟩ := ih l
      exact ⟨a,b.trans (lt_succ _),c⟩
    refine ⟨i,lt_succ _,_,?_,(Ordinal.add_sub_cancel_of_le l).symm⟩
    exact (add_lt_add_iff_left _).mp ((Ordinal.add_sub_cancel_of_le l).trans_lt h)
  | H₃ i d ih =>
    rw [sum_limit _ _ d] at h
    obtain ⟨b,g⟩ := Ordinal.lt_iSup.mp h
    obtain ⟨a,r,s⟩ := ih _ b.property g
    exact ⟨a,r.trans b.property,s⟩

def offset (f : Ordinal.{u} → Surreal.{u}) := ordinalSum (fun i => length (f i))

open scoped Classical in
def joinWords (f : Ordinal.{u} → Surreal.{u}) (n : Ordinal.{u}) : Surreal.{u} :=
  realize ⟨offset f n,fun k => decide (∃ i < n, ∃ j < length (f i),
    k.val = offset f i + j ∧ (word (f i)).plus j = true)⟩

variable (f : Ordinal.{u} → Surreal.{u})

theorem length_joinWords (n : Ordinal.{u}) :
    length (joinWords f n) = offset f n := length_realize _

theorem offset_lt (h : j < length (f i)) (l : i < n) : offset f i + j < offset f n := by
  refine (add_lt_add_left h _).trans_le ?_
  rw [offset,← sum_succ (fun i => length (f i))]
  exact sum_mono _ (succ_le_iff.mpr l)

theorem sign_joinWords (l : i < n) (h : j < length (f i)) :
    (word (joinWords f n)).plus (offset f i + j) = (word (f i)).plus j := by
  classical
  let s : Sequence := ⟨offset f n,fun k => decide (∃ i < n, ∃ j < length (f i),
    k.val = offset f i + j ∧ (word (f i)).plus j = true)⟩
  change (word (realize s)).plus (offset f i + j) = _
  rw [realize_sign s _ (offset_lt _ h l),Bool.eq_iff_iff]
  change decide (∃ a < n, ∃ b < length (f a),
    offset f i + j = offset f a + b ∧ (word (f a)).plus b = true) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a,_,b,hb,e,p⟩
    have u : i = a := le_antisymm
      (le_of_not_gt fun g => (offset_lt f hb g).not_le ((Ordinal.le_add_right _ _).trans_eq e))
      (le_of_not_gt fun g => (offset_lt f h g).not_le ((Ordinal.le_add_right _ _).trans_eq e.symm))
    subst a
    rwa [(Ordinal.add_left_cancel _).mp e]
  exact fun e => ⟨i,l,j,h,rfl,e⟩

namespace Blocks
variable (x : Surreal.{u})

def slice (i : Ordinal.{u}) :=
  realize ⟨blockWidth x i,fun j => (word x).plus (boundary x i + j.val)⟩

theorem slice_length (i : Ordinal.{u}) : length (slice x i) = blockWidth x i :=
  length_realize _

theorem slice_offset (h : i ≤ nu x) : offset (slice x) i = boundary x i :=
  (sum_agree (fun j _ => slice_length x j)).trans (boundary_sum x h)

theorem reconstruction : joinWords (slice x) (nu x) = x := by
  have e : length (joinWords (slice x) (nu x)) = length x :=
    (length_joinWords _ _).trans ((slice_offset x le_rfl).trans (boundary_all x))
  refine prefix_unique ⟨e.le,?_⟩ (extends_refl _) e
  intro k h
  obtain ⟨i,l,j,r,t⟩ := in_sum _ (h.trans_eq (length_joinWords _ _))
  change k = offset (slice x) i + j at t
  rw [t,sign_joinWords _ l r,slice_offset x l.le]
  exact realize_sign ⟨blockWidth x i,fun j => (word x).plus (boundary x i + j.val)⟩ j
    (r.trans_eq (slice_length x _))

/-- The interpretation of real coefficients is explicit. -/
def reducedTerm (embed : ℝ → Surreal.{u}) (i : Ordinal.{u}) :=
  if h : i < nu x then omegaMap (Reduction.reducedValue x (key x i h)) *
    embed (coeff x (key x i h)) else 0

variable (embed : ℝ → Surreal.{u})

theorem reduced_signs
    (blocks : ∀ i < nu x, slice x i = reducedTerm x embed i) :
    x = joinWords (reducedTerm x embed) (nu x) := by
  have agree : ∀ i ≤ nu x, offset (slice x) i = offset (reducedTerm x embed) i :=
    fun _ h => sum_agree (fun j l => congrArg length (blocks j (l.trans_le h)))
  have e : length (joinWords (slice x) (nu x)) = length (joinWords (reducedTerm x embed) (nu x)) :=
    (length_joinWords _ _).trans ((agree _ le_rfl).trans (length_joinWords _ _).symm)
  refine (reconstruction x).symm.trans (prefix_unique ⟨e.le,?_⟩ (extends_refl _) e)
  intro k h
  obtain ⟨i,l,j,r,t⟩ := in_sum _ (h.trans_eq (length_joinWords _ _))
  change k = offset (slice x) i + j at t
  rw [t,sign_joinWords _ l r,agree i l.le,blocks i l,
    sign_joinWords _ l (r.trans_eq (congrArg length (blocks i l)))]

/-- Corollary keycor from precisely the concatenation equality. -/
theorem keycor (h : x = joinWords (reducedTerm x embed) (nu x)) :
    length x = ordinalSum (fun i => length (reducedTerm x embed i)) (nu x) :=
  (congrArg length h).trans (length_joinWords _ _)

end Blocks
end Dissertation.Phase2.Signs
