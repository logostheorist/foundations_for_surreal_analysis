import SurrealAnalysis.Trees.P2SignPairs

/-! The pair count in B045 is the order type of a set of sign positions.
There is precisely one such position in each nonempty pair, including a
possible terminal unpaired plus block. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Pairs
open Dissertation.B045
open Ordinal Order
variable (w : Word.{u}) {i j p q : Ordinal.{u}}

private theorem change_before (h : start w i < w.len) (l : j < start w i) :
    ∃ k, j ≤ k ∧ k < start w i ∧ w.plus k ≠ w.plus (start w i) := by
  obtain ⟨m,hm,_,r⟩ := earlier_pair w l
  have b := start_mono w (succ_le_iff.mpr hm)
  have t := b.trans_lt h
  cases e : w.plus (start w i) with
  | false =>
    have p := end_plus w t
    have d : start w (succ m) ≠ start w i := fun eq => by rw [eq, e] at p; contradiction
    exact ⟨_,r.le,b.lt_of_ne d,by rw [p]; decide⟩
  | true =>
    have a : middle w m < start w (succ m) := mid_lt_end w ((mid_le_end _ _).trans_lt t)
    have s := max_lt r a
    exact ⟨_,le_max_left _ _,s.trans_le b,
      by rw [negative_run w (le_max_right _ _) s]; decide⟩

theorem marker_exists (h : i < size w) :
    ∃ k, start w i ≤ k ∧ k < start w (succ i) ∧ w.marker k := by
  have a := (active w).mp h
  have b := begin_le_mid w i
  rcases lt_or_ge (middle w i) w.len with t|t
  · have m := mid_minus w t
    refine ⟨_,b,mid_lt_end w t,?_,.inl m⟩
    rcases b.eq_or_lt with e|l
    · rw [← e]
      exact fun j hj => change_before w a hj
    intro j hj
    have g := max_lt hj l
    exact ⟨_,le_max_left _ _,g,by rw [positive_run w (le_max_right _ _) g,m]; decide⟩
  · exact ⟨_,le_rfl,advances w a,fun _ hj => change_before w a hj,
      .inr (fun _ l r => positive_run w l (r.trans_le t))⟩

private theorem no_two_markers (lp : start w i ≤ p) (rq : q < start w (succ i))
    (mp : w.marker p) (mq : w.marker q) (pq : p < q) : False := by
  obtain ⟨k,l,r,d⟩ := mq.1 p pq
  rcases lt_or_ge p (middle w i) with t|t
  · have e := positive_run w lp t
    have pos := mp.2.resolve_left (by rw [e]; decide)
    have b := rq.trans_le (start_le _ _)
    exact d ((pos _ l (r.trans b)).trans (pos _ pq.le b).symm)
  · exact d ((negative_run w (t.trans l) (r.trans rq)).trans
      (negative_run w (t.trans pq.le) rq).symm)

theorem marker_unique (lp : start w i ≤ p) (rp : p < start w (succ i))
    (lq : start w i ≤ q) (rq : q < start w (succ i)) (mp : w.marker p) (mq : w.marker q) :
    p = q := le_antisymm (le_of_not_gt (no_two_markers w lq rp mq mp))
      (le_of_not_gt (no_two_markers w lp rq mp mq))

/-- Match the first unused pair and B045's order type in the *same*
universe, by exhibiting a surjective strict order embedding. -/
theorem size_eq_count : size w = w.count := by
  let d := size w
  let idx := typein (α := d.toType) (· < ·)
  have pick (a : d.toType) :
      ∃ p : w.positions, start w (idx a) ≤ w.index p ∧ w.index p < start w (succ (idx a)) := by
    obtain ⟨k,l,r,m⟩ := marker_exists w (show idx a < size w from typein_lt_self a)
    obtain ⟨t,e⟩ := typein_surj (α := w.len.toType) (· < ·)
      (show k < type (α := w.len.toType) (· < ·) by rw [type_toType]; exact r.trans_le (start_le _ _))
    subst k
    exact ⟨⟨t,m⟩,l,r⟩
  choose f hf using pick
  have inc : StrictMono f := by
    intro a b ab
    have l : idx a < idx b := (typein_lt_typein _).mpr ab
    exact (typein_lt_typein (α := w.len.toType) (· < ·)).mp
      ((hf a).2.trans_le ((start_mono w (succ_le_iff.mpr l)).trans (hf b).1))
  have all : Function.Surjective f := by
    intro p
    have h : w.index p < start w d := (typein_lt_self p.val).trans_eq (start_size w).symm
    obtain ⟨j,jl,l,r⟩ := earlier_pair w h
    obtain ⟨a,e⟩ := typein_surj (α := d.toType) (· < ·)
      (show j < type (α := d.toType) (· < ·) by rw [type_toType]; exact jl)
    subst j
    exact ⟨a,Subtype.ext (typein_injective (α := w.len.toType) (· < ·)
      (marker_unique w (hf a).1 (hf a).2 l r (f a).property p.property))⟩
  exact (type_toType d).symm.trans
    (RelIso.ofSurjective (RelEmbedding.ofMonotone f inc) all).ordinal_type_eq

theorem pair_of_position (h : p < w.len) :
    ∃! i, i < w.count ∧ start w i ≤ p ∧ p < start w (succ i) := by
  obtain ⟨i,g,l,r⟩ := earlier_pair w (h.trans_eq (start_size w).symm)
  refine ⟨i,⟨g.trans_eq (size_eq_count w),l,r⟩,?_⟩
  intro j a
  apply le_antisymm
  · exact le_of_not_gt fun ij => r.not_le ((start_mono w (succ_le_iff.mpr ij)).trans a.2.1)
  · exact le_of_not_gt fun ji => a.2.2.not_le ((start_mono w (succ_le_iff.mpr ji)).trans l)

end Dissertation.Phase2.Signs.Pairs
