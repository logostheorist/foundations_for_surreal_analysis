import SurrealAnalysis.Passing.PassingThree

/-! Correction 139. Check the domain before applying the binary relation. -/
noncomputable section
universe u
namespace Dissertation.Passing
open Ordinal Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
local notation "ι" => Ordinal.toSurreal

def Succeeds (p q : ChainReview.Pair.{u}) : Prop :=
  ChainReview.Allowed p ∧ ChainReview.Allowed q ∧ ChainReview.Red p q

variable {p q : ChainReview.Pair.{u}}

/-- For any two nonzero coefficients. No magnitude bound is needed here. -/
theorem passage_iff (hs : p.2 ≠ 0) (hr : q.2 ≠ 0) :
    Succeeds p q ↔ p.1 < q.1 ∧ (∀ n : Ordinal.{u}, p.1 ≠ ι n) ∧
      alpha p.1 = alpha q.1 ∧ ((∀ n : Ordinal.{u}, q.1 ≠ ι n) ∨ ¬ dyadic q.2) := by
  constructor
  · rintro ⟨_,hq,h⟩
    obtain ⟨lt,eq⟩ := (ChainReview.reduction_iff hq).mp h
    refine ⟨lt,?_,eq,?_⟩
    · intro n hn
      have r : alpha q.1 = n := eq.symm.trans ((congrArg alpha hn).trans (fixed n))
      have hh := major q.1
      rw [r,← hn] at hh
      exact lt.not_le hh
    · by_cases hd : dyadic q.2
      · exact Or.inl (fun n he => hq.2 n he hd)
      · exact Or.inr hd
  · rintro ⟨lt,hp,eq,h⟩
    have aq : ChainReview.Allowed q :=
      ⟨hr,fun n en => h.elim (fun g => (g n en).elim) id⟩
    exact ⟨⟨hs,fun n en => (hp n en).elim⟩,aq,(ChainReview.reduction_iff aq).mpr ⟨lt,eq⟩⟩

theorem admissible_failure (ap : ChainReview.Allowed p) (aq : ChainReview.Allowed q) :
    ¬ Succeeds p q ↔ q.1 ≤ p.1 ∨ alpha p.1 ≠ alpha q.1 := by
  rw [Succeeds,and_iff_right ap,and_iff_right aq,ChainReview.reduction_iff aq]
  constructor
  · intro h
    rcases lt_or_ge p.1 q.1 with lt | ge
    · exact Or.inr (fun eq => h ⟨lt,eq⟩)
    · exact Or.inl ge
  · rintro (ge | ne) ⟨lt,eq⟩
    · exact lt.not_le ge
    · exact ne eq

variable {a b d e : Surreal.{u}}

/-- The leading coefficient is nonzero even outside the pair domain. -/
theorem leading_ne_zero (i : Index a e) : (leadingPair a e).2 ≠ 0 := by
  let t := (onto e).choose
  change Scale.coeff a t ≠ 0
  rw [Scale.nonzero_iff,Scale.active_iff,t.weak.trunc_zero i.1]
  intro ht
  have sm := t.strict.symm (t.strict.close a)
  change ¬ Dom t.val (a - t.strict.trunc a) at sm
  rw [ht,_root_.sub_zero a] at sm
  exact sm i.2

/-- This equivalence holds even without first reduction of the inputs. -/
theorem leading_passage (ib : Index b d) (ia : Index a e) :
    Succeeds (leadingPair b d) (leadingPair a e) ↔
      d < e ∧ (∀ n : Ordinal.{u}, d ≠ ι n) ∧ alpha d = alpha e ∧
      ((∀ n : Ordinal.{u}, e ≠ ι n) ∨ ¬ dyadic (leadingPair a e).2) :=
  passage_iff (leading_ne_zero ib) (leading_ne_zero ia)

theorem no_crossing (h : Red b a) : ¬ (b < 0 ∧ 0 < a) := by
  rintro ⟨hb,ha⟩
  exact (opposite_signs hb ha).2 h

private theorem negative_allowed (i : Index a e) (hn : e < 0) :
    ChainReview.Allowed (leadingPair a e) :=
  ⟨leading_ne_zero i,fun n en => (hn.not_le ((nonneg n).trans_eq en.symm)).elim⟩

theorem equal_indices (h : 3 * a = 4 * omegaMap (-1)) :
    Red (omegaMap (-1)) a ∧
    ChainReview.Allowed (leadingPair (omegaMap (-1)) (-1 : Surreal.{u})) ∧
    ChainReview.Allowed (leadingPair a (-1)) ∧
    ¬ Succeeds (leadingPair (omegaMap (-1)) (-1)) (leadingPair a (-1)) := by
  obtain ⟨ia,red,_⟩ := four_thirds h
  have neg : (-1 : Surreal.{u}) < 0 := by norm_num
  exact ⟨red,negative_allowed (om_index _) neg,negative_allowed ia neg,
    fun r => (lt_irrefl (-1 : Surreal.{u})) r.2.2.1⟩

theorem reversed_indices :
    Red (-omegaMap (-1 : Surreal.{u})) (-omegaMap (-2)) ∧
    ChainReview.Allowed (leadingPair (-omegaMap (-1 : Surreal.{u})) (-1)) ∧
    ChainReview.Allowed (leadingPair (-omegaMap (-2 : Surreal.{u})) (-2)) ∧
    ¬ Succeeds (leadingPair (-omegaMap (-1 : Surreal.{u})) (-1))
      (leadingPair (-omegaMap (-2)) (-2)) := by
  obtain ⟨ib,ia,h,no⟩ := negative_pair.{u}
  exact ⟨h,negative_allowed ib (by norm_num),negative_allowed ia (by norm_num),
    fun r => no r.2.2⟩

end Dissertation.Passing

#print axioms Dissertation.Passing.passage_iff
#print axioms Dissertation.Passing.admissible_failure
#print axioms Dissertation.Passing.leading_ne_zero
#print axioms Dissertation.Passing.leading_passage
#print axioms Dissertation.Passing.no_crossing
#print axioms Dissertation.Passing.equal_indices
#print axioms Dissertation.Passing.reversed_indices
