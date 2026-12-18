import SurrealAnalysis.Nested.P2NestedScales

/-! Rank equations for pure exponentials and rescaled monomials.
Only a rank satisfying the recurrence is used. Its existence is a
separate obligation when the prefix theorem is absent. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested Dissertation.GeneralRank
open Scale (coeff active)
open scoped Classical

variable {x y z : Surreal.{u}} {e d : Scale.{u}} {r : ℝ} {L : Scale.{u} → Surreal.{u}}
variable {f : Surreal.{u} → Ordinal.{u}} {E : Surreal.{u} → Surreal.{u}}

theorem rank_le (h : IsRank (Strict (related L)) f) (a : related L x y)
    (nx : x ≠ 0) (ny : y ≠ 0) : f x ≤ f y := by
  by_cases p : x = y
  · exact (congrArg f p).le
  · exact (descends h ⟨nx,ny,a,p⟩).le

theorem rank_sign (h : IsRank (Strict (related L)) f) (e : Scale.{u}) (r : ℝ) :
    f (e.val * real (sgn r)) = f e.val := by
  unfold sgn
  split
  · simp
  · simpa using (neg_rank h e.val).symm

theorem rank_multiple (h : IsRank (Strict (related L)) f) (p : PurelyInfinite (L e) ∧ L e ≠ 0)
    (ne : r ≠ 0) (a : r ≠ 1) (b : r ≠ -1) :
    f (e.val * real r) = Order.succ (f e.val) := by
  apply le_antisymm
  · apply (h _ _).mpr
    intro t ht
    obtain ⟨nt,_,q,u⟩ := ht
    obtain ⟨d,rfl,m,k,v⟩ := (single_pred q nt).resolve_left u
    rw [rank_sign h]
    exact Order.lt_succ_iff.mpr (rank_le h (scale_relation m k v).1 d.pos.ne' e.pos.ne')
  · rw [Order.succ_le_iff,← rank_sign h e r]
    apply descends h
    exact ⟨scalar_ne _ (sign_ne _),scalar_ne _ ne,normalized p ne,fun q => by
      have t := real_strict.injective (mul_left_cancel₀ e.pos.ne' q)
      unfold sgn at t
      split at t
      · exact a t.symm
      · exact b t.symm⟩

theorem exp_eq (p : ExpData E) : expRelated E = related p.logScale := by
  funext a b
  exact propext (exists_congr fun n => exp_level_iff p n)

theorem exponent_rank (p : ExpData E) (h : IsRank (Strict (related p.logScale)) f)
    (a : Surreal.{u}) (pa : PurelyInfinite a) : f a = f (E a) := by
  induction a using (rank_wf h).induction with
  | h a ih =>
    by_cases ne : a = 0
    · rw [ne,p.zero,at_zero h]
      simpa using (vanishing_unit h p.log_injective p.log_unit 1).symm
    obtain ⟨e,u⟩ := (p.monomials _).mp ⟨a,pa,rfl⟩
    have eq := p.increasing.injective ((p.exp_log e).trans u)
    have pe : PurelyInfinite (p.logScale e) ∧ p.logScale e ≠ 0 := eq.symm ▸ And.intro pa ne
    rw [← u]
    apply le_antisymm
    · apply (h _ _).mpr
      intro b hb
      have pb := pure_related p hb.2.2.1 pa
      obtain ⟨d,v⟩ := (p.monomials _).mp ⟨b,pb,rfl⟩
      have eb := p.increasing.injective ((p.exp_log d).trans v)
      rw [ih b hb pb,← v]
      apply descends h
      refine ⟨d.pos.ne',e.pos.ne',(scale_relation ?_ pe ?_).1,?_⟩
      · exact eb.symm ▸ And.intro pb hb.1
      · rw [eb,eq]
        exact hb.2.2.1
      · exact fun he => hb.2.2.2 (p.increasing.injective (v.symm.trans (he.trans u)))
    · apply (h _ _).mpr
      intro b hb
      obtain ⟨d,rfl,g⟩ := scale_pred hb.2.2.1 hb.1
      obtain ⟨pd,_,w⟩ := g.resolve_left hb.2.2.2
      have r : Strict (related p.logScale) (p.logScale d) a := by
        rw [← eq]
        exact ⟨pd.2,pe.2,w,fun he => hb.2.2.2 (congrArg Scale.val (p.log_injective he))⟩
      rw [← p.exp_log d,← ih _ r pd.1]
      exact descends h r

theorem two_ranks (p : ExpData E) (h : IsRank (Strict (expRelated E)) f)
    (a : Surreal.{u}) (pa : PurelyInfinite a) : f a = f (E a) ∧ f a = f (-E a) := by
  rw [exp_eq p] at h
  have b := exponent_rank p h a pa
  exact ⟨b,b.trans (neg_rank h _)⟩

theorem multiple_rank (p : ExpData E) (h : IsRank (Strict (expRelated E)) f)
    (m : e.val ≠ 1) (ne : r ≠ 0) (a : r ≠ 1) (b : r ≠ -1) :
    f (e.val * real r) = Order.succ (f e.val) ∧ f e.val < f (e.val * real r) := by
  rw [exp_eq p] at h
  have t : p.logScale e ≠ 0 := fun u =>
    m ((p.exp_log _).symm.trans ((congrArg E u).trans p.zero))
  rw [rank_multiple h ⟨p.log_pure e,t⟩ ne a b]
  exact ⟨rfl,Order.lt_succ _⟩

end Dissertation.Phase2.Truncations
