import SurrealAnalysis.Gaps.P2CuestaGapCoefficients

/-! The decreasing support of a narrow gap is indexed by all ordinals.
Ranks are the local positions in ordinary surreal normal forms. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff active)
variable {G : Sides.{u}} {e d : Scale.{u}} {x y : Surreal.{u}}

theorem support_rank_le (h : ∀ f : Scale.{u}, e.val < f.val → f ∈ active x → f ∈ active y) :
    (supportScan x).before e ≤ (supportScan y).before e := by
  generalize k : (supportScan x).before e = i
  induction i using Ordinal.induction generalizing e with
  | h i ih =>
    by_contra! l
    obtain ⟨d,hd,p⟩ := (supportScan x).full ((supportScan y).before e)
      (l.trans_le (k.symm.le.trans ((supportScan x).bound _)))
    have w : e.val < d.val := lt_of_not_ge fun u =>
      (p.trans_lt (l.trans_eq k.symm)).not_le (by
        rcases u.eq_or_lt with a|a
        · rw [Scale.ext_val a]
        exact (supportScan x).mono _ _ a)
    have q := ih _ l (e := d) (fun f a => h f (w.trans a)) p
    exact ((supportScan y).step _ _ (h d w hd) w).not_le q

theorem rank_same (h : Above e x y) :
    (supportScan x).before e = (supportScan y).before e := by
  apply le_antisymm
  · exact support_rank_le fun f l g => (f.nonzero_iff).mp ((h f l) ▸ (f.nonzero_iff.mpr g))
  · exact support_rank_le fun f l g => (f.nonzero_iff).mp ((h f l).symm ▸ (f.nonzero_iff.mpr g))

theorem gap_rank_exists (g : OrdinaryGap G) (h : Narrow G) (e : Scale.{u}) :
    ∃ x, ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = gapCoeff G d := by
  obtain ⟨l,_,t⟩ := stable_exists g.1 h e
  exact ⟨l,fun _ k => (t.trunc g.1 k).1.symm⟩

def gapRank (g : OrdinaryGap G) (h : Narrow G) (e : Scale.{u}) :=
  (supportScan (gap_rank_exists g h e).choose).before e

theorem gapRank_eq (g : OrdinaryGap G) (h : Narrow G)
    (p : ∀ d : Scale.{u}, e.val < d.val → coeff x d = gapCoeff G d) :
    gapRank g h e = (supportScan x).before e :=
  rank_same fun d l => ((gap_rank_exists g h e).choose_spec d l.le).trans (p d l).symm

theorem gapRank_lt (g : OrdinaryGap G) (h : Narrow G) (p : gapCoeff G e ≠ 0)
    (k : d.val < e.val) : gapRank g h e < gapRank g h d := by
  obtain ⟨x,v⟩ := gap_rank_exists g h d
  rw [gapRank_eq g h (fun f l => v f (k.trans l).le),gapRank_eq g h (fun f l => v f l.le)]
  exact (supportScan x).step _ _ (e.nonzero_iff.mp (by rw [v e k.le]; exact p)) k

theorem gapRank_injective (g : OrdinaryGap G) (h : Narrow G) :
    Function.Injective (fun e : {e // gapCoeff G e ≠ 0} => gapRank g h e.val) := by
  intro a b k
  rcases lt_trichotomy a.val.val b.val.val with l|l|l
  · exact ((gapRank_lt g h b.property l).ne k.symm).elim
  · exact Subtype.ext (Scale.ext_val l)
  · exact ((gapRank_lt g h a.property l).ne k).elim

theorem gap_support_large (g : OrdinaryGap G) (h : Narrow G) :
    ¬ Small.{u} {e // gapCoeff G e ≠ 0} := by
  intro sm
  let I := {e // gapCoeff G e ≠ 0}
  let f : Shrink.{u} I → I := (equivShrink I).symm
  obtain ⟨z,_,a⟩ := interpolate (I := PEmpty.{u+1}) PEmpty.elim
    (fun i => power (f i).val) (fun i => i.elim)
  obtain ⟨e,rfl⟩ := onto z
  obtain ⟨d,v,w⟩ := gap_support_unbounded g h e
  obtain ⟨i,hi⟩ := (equivShrink I).symm.surjective ⟨d,v⟩
  have t := power_lt.mp (a i)
  change e.val < (f i).val.val at t
  change f i = _ at hi
  rw [hi] at t
  exact w.asymm t

theorem gapRank_full (g : OrdinaryGap G) (h : Narrow G) (i : Ordinal.{u}) :
    ∃ e : Scale.{u}, gapCoeff G e ≠ 0 ∧ gapRank g h e = i := by
  have unbounded : ∃ e : Scale.{u}, i < gapRank g h e := by
    by_contra! b
    let k : {e // gapCoeff G e ≠ 0} → Set.Iio (Order.succ i) :=
      fun e => ⟨gapRank g h e.val,Order.lt_succ_iff.mpr (b e.val)⟩
    exact gap_support_large g h (small_of_injective
      (show Function.Injective k from fun _ _ l => gapRank_injective g h (congrArg Subtype.val l)))
  obtain ⟨e,v⟩ := unbounded
  obtain ⟨x,p⟩ := gap_rank_exists g h e
  rw [gapRank_eq g h (fun d l => p d l.le)] at v
  obtain ⟨d,hd,k⟩ := (supportScan x).full i (v.trans_le ((supportScan x).bound _))
  have t : e.val < d.val := lt_of_not_ge fun l => (k.trans_lt v).not_le (by
    rcases l.eq_or_lt with a|a
    · rw [Scale.ext_val a]
    exact (supportScan x).mono _ _ a)
  exact ⟨d,by rw [← p d t.le]; exact d.nonzero_iff.mpr hd,
    (gapRank_eq g h (fun f l => p f (t.trans l).le)).trans k⟩

end Dissertation.Phase2.Cuesta
