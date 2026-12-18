import SurrealAnalysis.Gaps.P2CuestaLastCenter
import SurrealAnalysis.NormalForms.P2Hahn

/-! Conway classification, §2.4. The determined scales give a coherent
initial coefficient system. A missing ordinal index permits a common
center by set-length Hahn synthesis. Otherwise the system is a Type I sum. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff active)
variable {G : Sides.{u}} {e d : Scale.{u}} {x y : Surreal.{u}}

def centerValue (g : SectionGap G) (e : Scale.{u}) : Surreal.{u} := by
  classical
  exact if h : Determined G e then (center_exists g h).choose else 0

theorem centerValue_spec (g : SectionGap G) (h : Determined G e) :
    Center G e (centerValue g e) := by
  rw [centerValue,dif_pos h]
  exact (center_exists g h).choose_spec

def centerCoeff (g : SectionGap G) (e : Scale.{u}) : ℝ := coeff (centerValue g e) e

theorem center_nonzero (g : SectionGap G) (h : centerCoeff g e ≠ 0) : Determined G e := by
  by_contra bad
  exact h (by rw [centerCoeff,centerValue,dif_neg bad,coeff_zero])

theorem Center.coefficients (g : SectionGap G) (h : Determined G e) (v : Center G e x)
    (k : e.val ≤ d.val) : coeff x d = centerCoeff g d :=
  close_coeff ((centerValue_spec g (h.up k)).unique g (v.up k))

theorem Center.forced (g : SectionGap G) (h : Determined G e)
    (k : ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = centerCoeff g d) : Center G e x :=
  (centerValue_spec g h).move (strict_mem_iff.mpr
    (fun d l => (k d l).trans ((centerValue_spec g h).coefficients g h l).symm))

theorem no_center_comparison (g : SectionGap G) (k : ¬ ∃ x, commonCenter G x) :
    FirstComparison G (centerCoeff g) := by
  intro x
  have bad : ¬ commonCenter G x := fun p => k ⟨x,p⟩
  unfold commonCenter at bad
  push_neg at bad
  obtain ⟨e,p,q⟩ := bad
  let y := centerValue g e
  have v : Center G e y := centerValue_spec g p
  have m : ¬ e.strict.mem (x-y) := fun t => q (v.move t)
  have f : x ≠ y := fun w => m (by rw [w,sub_self]; exact e.strict.zero)
  rcases f.lt_or_lt with l|l
  · have a := (v x m).1 l
    obtain ⟨d,u,t,w⟩ := first_diff l (not_not.mp (show ¬ e.strict.mem (y-x) from
      fun b => m (e.strict.symm b)))
    rw [v.coefficients g p u] at w
    exact ⟨d,⟨w.ne,fun i j => (t i j).trans (v.coefficients g p (u.trans j.le))⟩,
      iff_of_true a w,iff_of_false (fun h => (g.1 _ a _ h).false) (not_lt_of_gt w)⟩
  · have a := (v x m).2 l
    obtain ⟨d,u,t,w⟩ := first_diff l (not_not.mp m)
    rw [v.coefficients g p u] at w
    exact ⟨d,⟨w.ne',fun i j => (t i j).symm.trans (v.coefficients g p (u.trans j.le))⟩,
      iff_of_false (fun h => (g.1 _ h _ a).false) (not_lt_of_gt w),iff_of_true a w⟩

def centerRank (g : SectionGap G) (e : Scale.{u}) := (supportScan (centerValue g e)).before e

theorem centerRank_eq (g : SectionGap G) (h : Determined G e) (v : Center G e x) :
    centerRank g e = (supportScan x).before e :=
  rank_same fun _ l => ((centerValue_spec g h).coefficients g h l.le).trans
    (v.coefficients g h l.le).symm

theorem centerRank_lt (g : SectionGap G) (v : centerCoeff g e ≠ 0)
    (w : centerCoeff g d ≠ 0) (l : d.val < e.val) : centerRank g e < centerRank g d := by
  have p := center_nonzero g w
  have h := centerValue_spec g p
  rw [centerRank_eq g (p.up l.le) (h.up l.le)]
  exact (supportScan _).step _ _ (e.nonzero_iff.mp (by rw [h.coefficients g p l.le]; exact v)) l

theorem centerRank_injective (g : SectionGap G) (v : centerCoeff g e ≠ 0)
    (w : centerCoeff g d ≠ 0) (l : centerRank g e = centerRank g d) : e = d := by
  rcases lt_trichotomy e.val d.val with h|h|h
  · exact ((centerRank_lt g w v h).ne l.symm).elim
  · exact Scale.ext_val h
  · exact ((centerRank_lt g v w h).ne l).elim

def AtRank (g : SectionGap G) (i : Ordinal.{u}) :=
  ∃ e, centerCoeff g e ≠ 0 ∧ centerRank g e = i

theorem centerRank_below (g : SectionGap G) (v : centerCoeff g e ≠ 0)
    {i : Ordinal.{u}} (l : i < centerRank g e) : AtRank g i := by
  have p := center_nonzero g v
  have w := centerValue_spec g p
  unfold centerRank at l
  obtain ⟨d,hd,t⟩ := (supportScan _).full i (l.trans_le ((supportScan _).bound _))
  have u : e.val < d.val := lt_of_not_ge fun a => (t.trans_lt l).not_le (by
    rcases a.eq_or_lt with b|b
    · rw [Scale.ext_val b]
    exact (supportScan _).mono _ _ b)
  exact ⟨d,by rw [← w.coefficients g p u.le]; exact d.nonzero_iff.mpr hd,
    (centerRank_eq g (p.up u.le) (w.up u.le)).trans t⟩

theorem centerRank_anti (g : SectionGap G) (v : centerCoeff g e ≠ 0)
    (w : centerCoeff g d ≠ 0) (l : centerRank g e < centerRank g d) :
    power d < power e := by
  apply power_lt.mpr
  by_contra! k
  rcases k.eq_or_lt with a|a
  · exact l.ne (congrArg _ (Scale.ext_val a))
  · exact l.asymm (centerRank_lt g w v a)

theorem centerRank_full (g : SectionGap G) (h : ¬ ∃ x, commonCenter G x)
    (i : Ordinal.{u}) : AtRank g i := by
  induction i using Ordinal.induction with
  | h i ih =>
    by_contra bad
    choose f p q using fun j : Set.Iio i => ih j j.property
    let s : Series.{u} := {
      size := i
      exponent := fun j => power (f j)
      scalar := fun j => centerCoeff g (f j)
      nonzero := p
      decreasing := fun j k l => centerRank_anti g (p j) (p k) (by rw [q,q]; exact l) }
    have a (d : Scale.{u}) : coeff s.total d = centerCoeff g d := by
      by_cases v : centerCoeff g d ≠ 0
      · have l : centerRank g d < i := by
          by_contra! t
          exact bad (t.eq_or_lt.elim (fun w => ⟨_,v,w.symm⟩) (centerRank_below g v))
        let j : Set.Iio i := ⟨centerRank g d,l⟩
        have eq := centerRank_injective g (p j) v (q j)
        exact ((s.represents_total d _).mpr ⟨j,congrArg power eq,congrArg (centerCoeff g) eq⟩).1
      · rw [not_ne_iff.mp v]
        by_contra k
        obtain ⟨j,t,_⟩ := (s.represents_total d _).mp ⟨rfl,k⟩
        have eq : f j = d := Scale.ext_val (by
          change power (f j) = power d at t
          rw [← scale_value,← scale_value,t])
        exact v (eq ▸ p j)
    exact h ⟨s.total,fun _ t => Center.forced g t (fun d _ => a d)⟩

theorem no_center_typeI (g : SectionGap G) (h : ¬ ∃ x, commonCenter G x) : TypeI G := by
  choose f p q using centerRank_full g h
  let s : ClassSeries.{u} := {
    exponent := fun j => power (f j)
    scalar := fun j => centerCoeff g (f j)
    nonzero := p
    decreasing := fun j k l => centerRank_anti g (p j) (p k) (by rw [q,q]; exact l) }
  refine ⟨s,centerCoeff g,fun e r => ?_,no_center_comparison g h⟩
  change _ ↔ ∃ j, power (f j) = power e ∧ centerCoeff g (f j) = r
  constructor
  · rintro ⟨rfl,v⟩
    have a := centerRank_injective g (p (centerRank g e)) v (q _)
    exact ⟨_,congrArg power a,congrArg _ a⟩
  · rintro ⟨j,t,rfl⟩
    have a : f j = e := Scale.ext_val (by rw [← scale_value,← scale_value,t])
    exact ⟨congrArg _ a.symm,p j⟩

theorem conway_classification (g : SectionGap G) : TypeI G ∨ TypeII G := by
  by_cases h : ∃ x, commonCenter G x
  · exact .inr (common_typeII g h.choose_spec)
  · exact .inl (no_center_typeI g h)

end Dissertation.Phase2.Cuesta
