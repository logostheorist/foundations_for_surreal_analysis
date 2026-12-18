import SurrealAnalysis.Nested.P2NestedConvex

/-! The term inequalities in Fact 3(4). If a substituted monomial
would cross part of the preceding support, use convexity and apply
the induction hypothesis to a term of the shorter preceding sum. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested Dissertation.GeneralRank
open Scale (coeff active)
open scoped Classical
variable {x y z : Surreal.{u}} {e d : Scale.{u}} {r : ℝ}
    {f : Surreal.{u} → Ordinal.{u}} {E : Surreal.{u} → Surreal.{u}}

theorem scale_rank_le (p : ExpData E) (h : IsRank (Strict (related p.logScale)) f)
    (e : Scale.{u}) (r : ℝ) (ne : r ≠ 0) : f e.val ≤ f (e.val * real r) := by
  by_cases m : e.val = 1
  · rw [m,one_mul,vanishing_unit h p.log_injective p.log_unit]
    exact le_of_eq (by simpa using vanishing_unit h p.log_injective p.log_unit 1)
  have a : p.logScale e ≠ 0 := fun u => m
    ((p.exp_log _).symm.trans ((congrArg E u).trans p.zero))
  rw [← rank_sign h e r]
  exact rank_le h (normalized ⟨p.log_pure _,a⟩ ne)
    (scalar_ne e (sign_ne _)) (scalar_ne e ne)

theorem weak_ne (h : e ∈ active x) : e.weak.trunc x ≠ x := by
  intro t
  have k := Scale.weak_coeff x e e
  rw [t,if_neg (lt_irrefl _)] at k
  exact e.nonzero_iff.mpr h k

theorem nested_rank_term (p : ExpData E) (h : IsRank (Strict (related p.logScale)) f)
    (x : Surreal.{u}) (e : Scale.{u}) (he : e ∈ active x) :
    f (e.val * real (coeff x e)) ≤ f x := by
  induction x using (rank_wf h).induction generalizing e with
  | h x ih =>
    have u := e.nonzero_iff.mpr he
    have nx : x ≠ 0 := fun g => u ((congrArg (fun z => coeff z e) g).trans (coeff_zero e))
    apply (h _ _).mpr
    intro y hy
    obtain ⟨d,rfl,a,b,w⟩ := (single_pred hy.2.2.1 hy.1).resolve_left hy.2.2.2
    let z := e.weak.trunc x
    have k : Higher z e := head_higher _ _
    by_cases c : Higher z d
    · let v := z + d.val * real (sgn (coeff x e))
      have t : coeff v d = sgn (coeff x e) := by
        have o : coeff z d = 0 := not_ne_iff.mp fun l =>
          lt_irrefl _ (c _ (d.nonzero_iff.mp l))
        rw [show v = z + d.val * real (sgn (coeff x e)) from rfl,
          Scale.coeff_add,Pi.add_apply,o,zero_add,scalar_at]
      have hv : d ∈ active v := d.nonzero_iff.mp (by rw [t];exact sign_ne _)
      have nv : v ≠ 0 := fun l => (d.nonzero_iff.mpr hv)
        ((congrArg (fun z => coeff z d) l).trans (coeff_zero d))
      have q : related p.logScale v x := by
        obtain ⟨n,g⟩ := w
        refine ⟨n+1,d,e,coeff x e,a,b,u,⟨z,_,c,k,tail_lower x e,rfl,?_⟩,g⟩
        rw [← show e.weak.trunc x = z from rfl,← segment,add_sub_cancel]
      have unequal : v ≠ x := by
        intro eq
        have g : d = e := by
          apply Scale.ext_val
          apply le_antisymm
          · by_contra! l
            have hz : coeff z d ≠ 0 := by
              change coeff (e.weak.trunc x) d ≠ 0
              rw [Scale.weak_coeff,if_pos l,← eq]
              exact d.nonzero_iff.mpr hv
            exact lt_irrefl _ (c _ (d.nonzero_iff.mp hz))
          · by_contra! l
            apply u
            have j : coeff z e = 0 := by
              change coeff (e.weak.trunc x) e = 0
              rw [Scale.weak_coeff,if_neg (lt_irrefl _)]
            rw [← eq]
            change coeff (z + d.val * real _) e = _
            rw [Scale.coeff_add,Pi.add_apply,j,← pure_eq,pure_coeff,if_neg l.ne,add_zero]
        apply hy.2.2.2
        rw [g]
        exact congrArg (fun c => e.val * real c) (t.symm.trans (by rw [eq,g]))
      have lt : Strict (related p.logScale) v x := ⟨nv,nx,q,unequal⟩
      have i := ih v lt d hv
      rw [t] at i
      exact i.trans_lt (descends h lt)
    · unfold Higher at c
      push_neg at c
      obtain ⟨m,hm,md⟩ := c
      have nz : z ≠ 0 := fun l => (m.nonzero_iff.mpr hm)
        ((congrArg (fun z => coeff z m) l).trans (coeff_zero m))
      have cut : Strict (related p.logScale) z x := ⟨nz,nx,⟨0,e,rfl⟩,weak_ne he⟩
      have g : related p.logScale d.val m.val :=
        (related_convex p d.val).out (scale_relation a b w).1
          (related_refl _ _) ⟨(k m hm).le,md⟩
      rw [rank_sign h]
      exact (rank_le h g d.pos.ne' m.pos.ne').trans_lt
        ((scale_rank_le p h m _ (m.nonzero_iff.mpr hm)).trans_lt
          ((ih z cut m hm).trans_lt (descends h cut)))

theorem term_rank (p : ExpData E) (h : IsRank (Strict (expRelated E)) f)
    (he : e ∈ active x) :
    f (Scale.term x e) ≤ f x ∧
      ((∃ d ∈ active x, d.val < e.val) → f (Scale.term x e) < f x) := by
  rw [exp_eq p] at h
  rw [term_eq]
  refine ⟨nested_rank_term p h x e he,?_⟩
  rintro ⟨d,hd,l⟩
  have v : coeff (d.weak.trunc x) e = coeff x e := by rw [Scale.weak_coeff,if_pos l]
  have q : e ∈ active (d.weak.trunc x) := e.nonzero_iff.mp (by rw [v];exact e.nonzero_iff.mpr he)
  have k := nested_rank_term p h _ e q
  rw [v] at k
  have nz {t : Surreal.{u}} (a : e ∈ active t) : t ≠ 0 := fun g =>
    e.nonzero_iff.mpr a ((congrArg (fun z => coeff z e) g).trans (coeff_zero e))
  exact k.trans_lt (descends h ⟨nz q,nz he,⟨0,d,rfl⟩,weak_ne hd⟩)

end Dissertation.Phase2.Truncations
