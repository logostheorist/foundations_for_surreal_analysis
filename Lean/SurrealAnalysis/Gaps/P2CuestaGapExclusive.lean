import SurrealAnalysis.Gaps.P2CuestaGapClass

/-! The two gap normal forms are mutually exclusive. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff active)
variable {G : Sides.{u}} {e d : Scale.{u}} {x y : Surreal.{u}} {c : Scale.{u} → ℝ}

theorem Center.determined (h : Center G e x) : Determined G e := by
  have l := (h (x-e.val) (by
    rw [sub_right_comm,sub_self,zero_sub]
    exact fun v => v (by simp [Dom]; exact Dom.refl _))).1 (sub_lt_self x e.pos)
  have r := (h (x+e.val) (by
    rw [add_sub_cancel_left]
    exact fun v => v (Dom.refl _))).2 (lt_add_of_pos_right x e.pos)
  refine ⟨_,l,_,r,?_⟩
  rw [show x-e.val-(x+e.val) = -(e.val+e.val) by abel]
  exact domNeg ((Dom.refl _).add (Dom.refl _))

theorem first_comparison_center (h : FirstComparison G c)
    (m : ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = c d) : Center G e x := by
  intro y k
  obtain ⟨d,p,l,r⟩ := h y
  have f : e.val ≤ d.val := le_of_not_gt fun a => k (strict_mem_iff.mpr
    fun t b => (p.2 t (a.trans_le b)).trans (m t b).symm)
  have u : Above d y x := fun i j => (p.2 _ j).trans (m _ (f.trans j.le)).symm
  have v := m d f
  exact ⟨fun b => l.mpr ((monotone_coeff u b.le).trans_eq v |>.lt_of_ne p.1),
    fun b => r.mpr ((v.symm.trans_le (monotone_coeff (fun i j => (u i j).symm) b.le)).lt_of_ne p.1.symm)⟩

def ClassSeries.prefixSeries (s : ClassSeries.{u}) (i : Ordinal.{u}) : Series.{u} where
  size := i
  exponent j := s.exponent j.val
  scalar j := s.scalar j.val
  decreasing := fun _ _ h => s.decreasing h
  nonzero _ := s.nonzero _

theorem ClassSeries.coherent {s : ClassSeries.{u}} (h : s.Enumerates c)
    {i : Ordinal.{u}} (v : s.exponent i = power e) :
    ∃ x, ∀ d : Scale.{u}, e.val ≤ d.val → coeff x d = c d := by
  let f := s.prefixSeries (Order.succ i)
  refine ⟨f.total,fun d k => ?_⟩
  by_cases ne : c d ≠ 0
  · obtain ⟨j,t,b⟩ := (h d _).mp ⟨rfl,ne⟩
    have l : j ≤ i := le_of_not_gt fun m => (s.decreasing m).not_le
      (v.trans_le ((power_le.mpr k).trans_eq t.symm))
    exact ((f.represents_total d _).mpr ⟨⟨j,Order.lt_succ_iff.mpr l⟩,t,b⟩).1
  · rw [not_ne_iff.mp ne]
    by_contra g
    obtain ⟨j,t,b⟩ := (f.represents_total d _).mp ⟨rfl,g⟩
    exact ne (((h d _).mpr ⟨j.val,t,b⟩).1.trans_ne g)

theorem typeI_no_center (g : SectionGap G) (u : TypeI G) (p : commonCenter G x) : False := by
  obtain ⟨s,c,h,k⟩ := u
  let f (i : Ordinal.{u}) := (onto (s.exponent i)).choose
  have a (i) : power (f i) = s.exponent i := (onto _).choose_spec
  have v (i) : f i ∈ active x := by
    obtain ⟨y,w⟩ := ClassSeries.coherent h (a i).symm
    have b := first_comparison_center k w
    have m := close_coeff (b.unique g (p _ b.determined))
    exact (f i).nonzero_iff.mp (by
      rw [m,w _ le_rfl,((h _ _).mpr ⟨i,(a i).symm,rfl⟩).1]
      exact s.nonzero i)
  letI := Scale.small_support x
  exact not_injective_of_ordinal_of_small (fun i => (⟨f i,v i⟩ : active x))
    (fun i j w => s.decreasing.injective ((a i).symm.trans
       ((congrArg power (congrArg Subtype.val w)).trans (a j))))

theorem power_center (g : SectionGap G) : commonCenter (gapPower G) 0 := by
  rintro e ⟨l,p,r,q,h⟩
  have v : Dom r (r-l) := by
    have w : l+l < r := by
      rcases le_or_gt l 0 with b|b
      · exact (add_nonpos b b).trans_lt q.1
      by_contra! u
      have d : Dom r l := ⟨2,by
        rw [Nat.cast_ofNat,abs_of_pos q.1,abs_of_pos b,two_mul]; exact u⟩
      exact (g.1 _ (p.resolve_left b.not_le) _ q.2).not_le ((ind_le_ind q.1.ne' b.ne').mpr d)
    exact ⟨2,by rw [Nat.cast_ofNat,abs_of_pos q.1,abs_of_pos
      (sub_pos.mpr ((power_section g).1 _ p _ q)),two_mul]; linarith⟩
  intro y k
  rw [sub_zero] at k
  refine ⟨fun b => .inl b.le,fun b => ⟨b,?_⟩⟩
  exact g.upper q.2 ((ind_le_ind q.1.ne' b.ne').mpr
    ((v.trans (show Dom (r-l) e.val from e.weak.symm h)).trans (not_not.mp k)))

theorem reflect_center (h : commonCenter G 0) : commonCenter (reflectGap G) 0 := by
  rintro e ⟨l,p,r,q,u⟩ y k
  have v : Determined G e := ⟨-r,q,-l,p,by rwa [neg_sub_neg]⟩
  have w := h e v (-y) (by
    rw [sub_zero] at k ⊢
    exact fun m => k (by simpa only [neg_neg] using e.strict.neg m))
  exact ⟨fun t => w.2 (neg_pos.mpr t),fun t => w.1 (neg_lt_zero.mpr t)⟩

theorem translate_center (h : commonCenter G 0) (x : Surreal.{u}) :
    commonCenter (translateGap x G) x := by
  rintro e ⟨l,p,r,q,u⟩ y k
  have v : Determined G e := ⟨l-x,p,r-x,q,by rwa [sub_sub_sub_cancel_right]⟩
  have w := h e v (y-x) (by rwa [sub_zero])
  exact ⟨fun t => w.1 (sub_neg.mpr t),fun t => w.2 (sub_pos.mpr t)⟩

theorem gap_exclusive (g : SectionGap G) (h : TypeI G) : ¬ TypeII G := by
  rintro ⟨a,H,p,_,rfl|rfl⟩
  · exact typeI_no_center g h (translate_center (power_center p) a)
  · exact typeI_no_center g h (translate_center (reflect_center (power_center p)) a)

end Dissertation.Phase2.Cuesta
