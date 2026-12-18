import SurrealAnalysis.Majorants.P2SignInitial
import SurrealAnalysis.Fields.P2Arithmetic

/-! Addition cannot increase the total number of plus signs beyond
the natural sum. The proof uses inverse cofinality of canonical cuts. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.B025 (Extends canonical_interval)
open Dissertation.SurdReview (Prior canonical canonical_presents inverse_domination
  prior_shorter Between Presents)
open Ordinal _root_.Order
open scoped NaturalOps

variable {x y z : Surreal.{u}} {i : Ordinal.{u}}

private theorem count_limit (w : Word.{u}) (P : Ordinal.{u} → Prop) (h : i.IsLimit) :
    w.rank P i = ⨆ j : Set.Iio i, w.rank P j := by
  apply le_antisymm _ (Ordinal.iSup_le fun j => w.rank_mono _ j.property.le)
  apply le_of_not_gt
  intro g
  let k := ⨆ j : Set.Iio i, w.rank P j
  have l : w.atPos P k < i := (w.rank_iff _ _ _).mp g
  exact ((w.rank_iff P _ k).mpr (lt_succ _)).not_le
    (Ordinal.le_iSup (fun j : Set.Iio i => w.rank P j) ⟨_,h.succ_lt l⟩)

theorem plus_rank_shared (p : Extends x y) (b : i ≤ length x) :
    (word x).rank (positiveSign x) i = (word y).rank (positiveSign y) i := by
  induction i using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ i ih =>
    have l := succ_le_iff.mp b
    have e : positiveSign x i = positiveSign y i := by rw [positiveSign,positiveSign,p.2 i l]
    rw [Word.rank_next l,Word.rank_next (l.trans_le p.1),ih l.le,e]
  | H₃ i h ih =>
    rw [count_limit _ _ h,count_limit _ _ h]
    exact iSup_congr fun j => ih _ j.property (j.property.le.trans b)

theorem plus_prefix_le (p : Extends x y) : plusCount x ≤ plusCount y := by
  rw [← plus_total,← plus_total,plus_rank_shared p le_rfl]
  exact Word.rank_mono _ _ p.1

theorem left_plus_lt (p : x ∈ (canonical y).L) : plusCount x < plusCount y := by
  have l := prior_shorter p.1
  have e := visible p.1.1 p.2
  rw [Word.sym,if_pos (show length x < (word y).len from l)] at e
  have h : positiveSign y (length x) := by
    unfold positiveSign
    split at e
    · assumption
    contradiction
  rw [← plus_total,← plus_total,plus_rank_shared p.1.1 le_rfl]
  exact Word.rank_strict h l

theorem left_realization (u : i < plusCount x) :
    ∃ z ∈ (canonical x).L, plusCount z = i := by
  let j := (word x).atPos (positiveSign x) i
  have l : j < length x := ((word x).rank_iff _ _ _).mp (u.trans_eq (plus_total x).symm)
  have pos : positiveSign x j := (word x).member _ _ l
  obtain ⟨z,b,m⟩ := realise_prefix (word x) j l.le
  have q : Extends z x := by
    refine ⟨b.le.trans l.le,?_⟩
    intro k hk
    have h : k < j := (show k < length z from hk).trans_eq b
    have e := m k h
    rw [Word.sym,Word.sym,if_pos hk,if_pos (show k < (word x).len from h.trans l)] at e
    split at e <;> split at e <;> simp_all
  have t : z < x := by
    apply Address.compare.mp
    refine ⟨j,m,?_⟩
    rw [Word.end_at (show (word z).len = j from b),Word.sym,
      if_pos (show j < (word x).len from l),if_pos (show (word x).plus j = true from pos)]
    decide
  refine ⟨z,⟨⟨q,t.ne⟩,t⟩,?_⟩
  rw [← plus_total,plus_rank_shared q le_rfl,b]
  exact ((word x).increasing (positiveSign x)).injective
    ((word x).at_rank (positiveSign x) (fun _ => pos))

theorem prefix_interval (p : Extends x y) (h : x ≤ z) (l : z ≤ y) : Extends x z := by
  apply canonical_interval.mp
  exact ⟨fun t q => q.2.trans_le h,fun t q => l.trans_lt ((canonical_interval.mpr p).2 t q)⟩

theorem plus_add_le (x y : Surreal.{u}) : plusCount (x+y) ≤ plusCount x ♯ plusCount y := by
  induction x using (InvImage.wf length wellFounded_lt).induction generalizing y with
  | h x ih =>
    induction y using (InvImage.wf length wellFounded_lt).induction with
    | h y jh =>
      by_contra! bad
      obtain ⟨z,l,q⟩ := left_realization bad
      have c := Arithmetic.sum_uniform (canonical_presents x) (canonical_presents y)
      obtain ⟨t,ht,u⟩ := (inverse_domination c).1 z l
      have ub := plus_prefix_le (prefix_interval l.1.1 u (c.1.1 t ht).le)
      rw [q] at ub
      rcases ht with ⟨a,p,rfl⟩|⟨b,p,rfl⟩
      · exact (nadd_lt_nadd_right (left_plus_lt p) _).not_le
          (ub.trans (ih a (prior_shorter p.1) y))
      exact (nadd_lt_nadd_left (left_plus_lt p) _).not_le
        (ub.trans (jh b (prior_shorter p.1)))

end Dissertation.Phase2.Signs
