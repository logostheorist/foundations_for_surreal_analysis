import SurrealAnalysis.Gaps.P2CuestaTypeII

/-! Recovering the coefficients of a gap from sufficiently narrow brackets.
No classification of gaps is assumed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.CutReview Dissertation.Phase2.NormalForm
open Scale (coeff active)
variable {G : Sides.{u}} {e d : Scale.{u}} {l r x y : Surreal.{u}}

/-- The interval endpoints agree at and above e. -/
structure Stable (G : Sides.{u}) (e : Scale.{u}) (l r : Surreal.{u}) : Prop where
  left : l ∈ G.L
  right : r ∈ G.R
  close : e.strict.mem (l-r)

theorem Stable.weaken (h : Stable G e l r) (k : e.val ≤ d.val) : Stable G d l r :=
  ⟨h.left,h.right,fun p => h.close ((posDom e.pos.le k).trans p)⟩

theorem close_coeff (h : e.strict.mem (x-y)) : coeff x e = coeff y e := by
  have p := congrArg (fun t => coeff t e) (e.strict.trunc_eq h)
  simpa only [Scale.strict_coeff,if_pos le_rfl] using p

theorem Stable.agree (h : Stable G e l r) : coeff l e = coeff r e := close_coeff h.close

theorem Stable.compatible (s : Separated G) (h : Stable G e l r)
    (k : Stable G e x y) : coeff l e = coeff x e := by
  rcases le_total l x with p|p
  · exact h.agree.trans (close_coeff (e.strict.interval h.close p
      (s _ k.left _ h.right).le)).symm
  · exact (close_coeff (e.strict.interval k.close p (s _ h.left _ k.right).le)).trans k.agree.symm

theorem stable_exists (s : Separated G) (h : Narrow G) (e : Scale.{u}) :
    ∃ l r, Stable G e l r := by
  let d := (onto (power e-1)).choose
  have t : d.val < e.val :=
    power_lt.mp ((onto _).choose_spec.trans_lt (sub_lt_self _ zero_lt_one))
  obtain ⟨l,u,r,v,f⟩ := h _ d.pos
  have p := s _ u _ v
  exact ⟨l,r,u,v,e.strict.symm (Scale.nest t _ (posDom (sub_nonneg.mpr p.le) f.le))⟩

/-- A function of all scales. The default branch is excluded in applications. -/
def gapCoeff (G : Sides.{u}) (e : Scale.{u}) : ℝ := by
  classical
  exact if h : ∃ l r, Stable G e l r then coeff h.choose e else 0

theorem Stable.value (s : Separated G) (h : Stable G e l r) : gapCoeff G e = coeff l e := by
  have t : ∃ a b, Stable G e a b := ⟨l,r,h⟩
  rw [gapCoeff,dif_pos t]
  exact Stable.compatible s t.choose_spec.choose_spec h

theorem Stable.trunc (s : Separated G) (h : Stable G e l r) (k : e.val ≤ d.val) :
    gapCoeff G d = coeff l d ∧ gapCoeff G d = coeff r d :=
  ⟨(h.weaken k).value s,((h.weaken k).value s).trans (h.weaken k).agree⟩

def Differs (c : Scale.{u} → ℝ) (x : Surreal.{u}) (d : Scale.{u}) :=
  coeff x d ≠ c d ∧ ∀ e : Scale.{u}, d.val < e.val → coeff x e = c e

theorem Differs.unique {c : Scale.{u} → ℝ} (h : Differs c x e) (k : Differs c x d) :
    e = d := by
  rcases lt_trichotomy e.val d.val with l|l|l
  · exact (k.1 (h.2 _ l)).elim
  · exact Scale.ext_val l
  · exact (h.1 (k.2 _ l)).elim

def FirstComparison (G : Sides.{u}) (c : Scale.{u} → ℝ) :=
  ∀ x : Surreal.{u}, ∃ d : Scale.{u}, Differs c x d ∧
    (x ∈ G.L ↔ coeff x d < c d) ∧ (x ∈ G.R ↔ c d < coeff x d)

theorem first_diff (h : x < y) (f : Dom e.val (y-x)) :
    ∃ d : Scale.{u}, e.val ≤ d.val ∧ Above d x y ∧ coeff x d < coeff y d := by
  have p := sub_pos.mpr h
  obtain ⟨d,hd⟩ := onto (ind (y-x))
  have w := ind_spec p.ne'
  rw [← hd,scale_value] at w
  have a : Above d x y := above_mem.mpr (d.weak.symm w.1)
  have u : coeff (y-x) d ≠ 0 := by
    rw [Scale.nonzero_iff,Scale.active_iff,d.weak.trunc_zero w.1]
    intro g
    have k := d.strict.symm (d.strict.close (y-x))
    rw [g,sub_zero] at k
    exact k w.2
  rw [coeff_sub] at u
  exact ⟨d,domScale (f.trans w.1),a,(monotone_coeff a h.le).lt_of_ne (sub_ne_zero.mp u).symm⟩

theorem narrow_comparison (g : OrdinaryGap G) (h : Narrow G) :
    FirstComparison G (gapCoeff G) := by
  intro x
  rcases g.2.1 x with l|r
  · obtain ⟨y,v,p⟩ : ∃ y ∈ G.L, x < y := by
      by_contra! bad
      exact g.2.2.2.2.1 ⟨x,l,fun _ t => bad _ t⟩
    obtain ⟨e,_,k⟩ := Scale.exists_scale (sub_pos.mpr p).ne'
    obtain ⟨a,b,t⟩ := stable_exists g.1 h e
    have q := g.1 _ v _ t.right
    obtain ⟨d,m,u,w⟩ := first_diff (p.trans q)
      (k.trans (posDom (sub_pos.mpr p).le (sub_le_sub_right q.le x)))
    rw [← (t.trunc g.1 m).2] at w
    exact ⟨d,⟨w.ne,fun f j => (u f j).trans (t.trunc g.1 (m.trans j.le)).2.symm⟩,
      iff_of_true l w,iff_of_false (fun i => (g.1 _ l _ i).false) (not_lt_of_gt w)⟩
  · obtain ⟨y,v,p⟩ : ∃ y ∈ G.R, y < x := by
      by_contra! bad
      exact g.2.2.2.2.2 ⟨x,r,fun _ t => bad _ t⟩
    obtain ⟨e,_,k⟩ := Scale.exists_scale (sub_pos.mpr p).ne'
    obtain ⟨a,b,t⟩ := stable_exists g.1 h e
    have q := g.1 _ t.left _ v
    obtain ⟨d,m,u,w⟩ := first_diff (q.trans p)
      (k.trans (posDom (sub_pos.mpr p).le (sub_le_sub_left q.le x)))
    rw [← (t.trunc g.1 m).1] at w
    exact ⟨d,⟨w.ne',fun f j => (u f j).symm.trans (t.trunc g.1 (m.trans j.le)).1.symm⟩,
      iff_of_false (fun i => (g.1 _ i _ r).false) (not_lt_of_gt w),iff_of_true r w⟩

theorem gap_support_unbounded (g : OrdinaryGap G) (h : Narrow G) (e : Scale.{u}) :
    ∃ d : Scale.{u}, gapCoeff G d ≠ 0 ∧ d.val < e.val := by
  obtain ⟨l,r,t⟩ := stable_exists g.1 h e
  obtain ⟨d,u,_⟩ := narrow_comparison g h (e.strict.trunc l)
  have w := u.1
  rw [Scale.strict_coeff] at w
  split at w
  next k => exact (w (t.trunc g.1 k).1.symm).elim
  next k => exact ⟨d,w.symm,lt_of_not_ge k⟩

end Dissertation.Phase2.Cuesta
