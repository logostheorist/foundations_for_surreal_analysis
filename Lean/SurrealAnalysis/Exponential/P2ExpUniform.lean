import SurrealAnalysis.Exponential.P2ExpRecursion

/-! The cut argument uses only inequalities among finite Taylor sums.
No homomorphism law, inverse, ordinal formula or assumed solution. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Dissertation.B060 (length)
open scoped Dissertation.Phase2.Cuesta

variable {x y z a b : Surreal.{u}} {f : Map.{u}}

theorem direct (h : Prior x y ∨ Prior y x) (hx : Good f x) (hy : Good f y)
    (m : a ∈ factors (y-x)) : f x * a < f y := by
  rcases h with h|h
  · exact hy.1.1 _ (.inr ⟨x,option_iff.mpr h,a,m,rfl⟩)
  exact (lt_div_iff₀ m.1).mp (hx.1.2 _ ⟨y,option_iff.mpr h,a,m,rfl⟩)

theorem bounds (t : TaylorBounds.{u}) (ne : x ≠ y) (hx : Good f x) (hy : Good f y)
    (m : a ∈ factors (y-x)) : f x * a < f y := by
  by_cases p : Prior x y ∨ Prior y x
  · exact direct p hx hy m
  obtain ⟨z,q,r,k⟩ := (Signs.lexicographic x y).mp
    ⟨ne,fun h => p (.inl h),fun h => p (.inr h)⟩
  have d : (0 < z-x ∧ 0 < y-z) ∨ (z-x < 0 ∧ y-z < 0) := by
    rcases k with k|k
    · exact .inl ⟨sub_pos.mpr k.1,sub_pos.mpr k.2⟩
    exact .inr ⟨sub_neg.mpr k.2,sub_neg.mpr k.1⟩
  obtain ⟨v,hv,w,hw,e⟩ := t.split d (c := a) (by rwa [add_comm,sub_add_sub_cancel])
  have l := (lt_div_iff₀ hv.1).mp (hx.1.2 _ ⟨z,option_iff.mpr q,v,hv,rfl⟩)
  have u := hy.1.1 _ (.inr ⟨z,option_iff.mpr r,w,hw,rfl⟩)
  refine (mul_le_mul_of_nonneg_left e hx.pos.le).trans_lt ?_
  rw [← mul_assoc]
  exact (mul_lt_mul_of_pos_right l hw.1).trans u

theorem separated (t : TaylorBounds.{u}) (ih : ∀ y, Prior y x → Good f y) :
    Separated (sides f x (canonical x)) := by
  rintro _ h _ ⟨z,k,b,hb,rfl⟩
  have p := option_iff.mp k
  have hz := ih z p
  rcases h with rfl|⟨y,i,a,ha,rfl⟩
  · exact div_pos hz.pos hb.1
  have hy := ih y (option_iff.mp i)
  rw [lt_div_iff₀ hb.1,mul_assoc]
  by_cases ne : y = z
  · subst z
    have h := t.cancel (sub_ne_zero.mpr p.2.symm) ha (b := b) (by rwa [neg_sub])
    exact (mul_lt_mul_of_pos_left h hy.pos).trans_eq (mul_one _)
  obtain ⟨c,hc,e⟩ := t.merge (d := x-y) (e := z-x)
    (by rw [add_comm,sub_add_sub_cancel]; exact sub_ne_zero.mpr (Ne.symm ne)) ha hb
  rw [add_comm,sub_add_sub_cancel] at hc
  exact (mul_le_mul_of_nonneg_left e hy.pos.le).trans_lt (bounds t ne hy hz hc)

open Ordinal _root_.Order in
theorem canonical_good (t : TaylorBounds.{u}) (x : Surreal.{u}) : Good candidate x := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih => exact good_of_separated (separated t fun _ p => ih _ (prior_shorter p))

private theorem along {A : Sides.{u}} (p : Presents A x)
    (h : y ∈ A.L ∪ A.R) : y ≠ x :=
  h.elim (fun k => (p.1.1 _ k).ne) (fun k => (p.1.2 _ k).ne')

private theorem nearer {A : Sides.{u}} (p : Presents A x) (h : Prior y x) :
    ∃ z ∈ A.L ∪ A.R, y = z ∨ (y < z ∧ z < x) ∨ (x < z ∧ z < y) := by
  have d := inverse_domination p
  rcases option_iff.mpr h with l|r
  · obtain ⟨z,k,e⟩ := d.1 _ l
    exact ⟨z,.inl k,e.eq_or_lt.imp_right (fun a => .inl ⟨a,p.1.1 _ k⟩)⟩
  obtain ⟨z,k,e⟩ := d.2 _ r
  exact ⟨z,.inr k,e.eq_or_lt.imp Eq.symm (fun a => .inr ⟨p.1.2 _ k,a⟩)⟩

theorem uniform_candidate (t : TaylorBounds.{u}) : UniformCut candidate.{u} := by
  intro x A p _ _
  rw [← sides_eq p]
  have g := canonical_good t
  apply cofinal_value (g x)
  · constructor
    · rintro _ (rfl|⟨y,h,a,ha,rfl⟩)
      · exact ⟨0,.inl rfl,le_rfl⟩
      obtain ⟨z,k,rfl|u⟩ := nearer p (option_iff.mp h)
      · exact ⟨_,.inr ⟨_,k,a,ha,rfl⟩,le_rfl⟩
      have d : (0 < z-y ∧ 0 < x-z) ∨ (z-y < 0 ∧ x-z < 0) :=
        u.imp (fun v => ⟨sub_pos.mpr v.1,sub_pos.mpr v.2⟩)
          (fun v => ⟨sub_neg.mpr v.2,sub_neg.mpr v.1⟩)
      obtain ⟨v,hv,w,hw,e⟩ := t.split d (c := a) (by rwa [add_comm,sub_add_sub_cancel])
      refine ⟨_,.inr ⟨z,k,w,hw,rfl⟩,(mul_le_mul_of_nonneg_left e (g _).pos.le).trans ?_⟩
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right (bounds t
        (u.elim (fun l => l.1.ne) (fun r => r.2.ne')) (g _) (g _) hv) hw.1).le
    rintro _ ⟨y,h,a,ha,rfl⟩
    obtain ⟨z,k,rfl|u⟩ := nearer p (option_iff.mp h)
    · exact ⟨_,⟨_,k,a,ha,rfl⟩,le_rfl⟩
    have d : (0 < y-z ∧ 0 < z-x) ∨ (y-z < 0 ∧ z-x < 0) :=
      u.symm.imp (fun v => ⟨sub_pos.mpr v.2,sub_pos.mpr v.1⟩)
        (fun v => ⟨sub_neg.mpr v.1,sub_neg.mpr v.2⟩)
    obtain ⟨v,hv,w,hw,e⟩ := t.split d (c := a) (by rwa [sub_add_sub_cancel])
    refine ⟨_,⟨z,k,w,hw,rfl⟩,?_⟩
    rw [div_le_div_iff hw.1 ha.1]
    refine (mul_le_mul_of_nonneg_left e (g _).pos.le).trans ?_
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right (bounds t
      (u.elim (fun l => l.1.ne') (fun r => r.2.ne)) (g _) (g _) hv) hw.1).le
  constructor
  · rintro _ (rfl|⟨y,h,a,ha,rfl⟩)
    · exact (g _).pos
    exact bounds t (along p h) (g _) (g _) ha
  rintro _ ⟨y,h,a,ha,rfl⟩
  exact (lt_div_iff₀ ha.1).mpr (bounds t (along p h).symm (g _) (g _) ha)

theorem generated_candidate (t : TaylorBounds.{u}) :
    Syntax.Generated (liftOne candidate.{u}) := (entire (uniform_candidate t)).2.2.1

end Dissertation.Phase2.Compounds.Exponential
