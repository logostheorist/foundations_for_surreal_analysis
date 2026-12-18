import SurrealAnalysis.Paths.P2Paths
import SurrealAnalysis.Nested.P2TermRank

/-! Fact 9(8–10). Equal rank forces the last support position at each
step. The Ressayre leader and a signed term need not have equal rank. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Truncations Compounds.Exponential Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta
variable {x y z : Surreal.{u}} {f : Surreal.{u} → Ordinal.{u}}
variable (p : ExpData candidate.{u}) (h : IsRank (Strict (expRelated candidate)) f)

theorem term_index {e : Scale.{u}} (t : e ∈ Scale.active x) :
    omegaMap (ind (Scale.term x e)) = e.val := by
  have a : Arch (Scale.term x e) (omegaMap (power e)) := by
    rw [scale_value]
    exact ⟨Scale.size_of_term _ _,Scale.term_dom t⟩
  rw [(ind_eq_iff (show Scale.term x e ≠ 0 from t)).mpr a,scale_value]

include p h

theorem ranks (t : y ∈ terms x) :
    f (ell y) ≤ f y ∧ f y ≤ f x := by
  obtain ⟨⟨e,m⟩,rfl⟩ := t
  refine ⟨?_,(term_rank p h m).1⟩
  change f (ell (Scale.term x e)) ≤ f (Scale.term x e)
  have a : ell (Scale.term x e) = p.logScale e := by
    rw [ell,term_index m,← p.exp_log e,log_exp]
  rw [a,(two_ranks p h _ (p.log_pure e)).1,p.exp_log,term_eq]
  rw [exp_eq p] at h
  exact scale_rank_le p h e _ (e.nonzero_iff.mpr m)

theorem last (t : y ∈ terms x) (v : f y = f x) :
    ∃ e ∈ Scale.active x, Scale.term x e = y ∧ ∀ d ∈ Scale.active x, e.val ≤ d.val := by
  obtain ⟨⟨e,m⟩,rfl⟩ := t
  exact ⟨e,m,rfl,fun d b => le_of_not_gt fun l => ((term_rank p h m).2 ⟨d,b,l⟩).ne v⟩

theorem same_last (t : y ∈ terms x) (v : f y = f x) (s : z ∈ terms x) (w : f z = f x) :
    y = z := by
  obtain ⟨e,m,rfl,b⟩ := last p h t v
  obtain ⟨d,n,rfl,c⟩ := last p h s w
  rw [Scale.ext_val ((b d n).antisymm (c e m))]

theorem at_node (P : Branch x) (i : ℕ) : f (ell (P.val i)) ≤ f (P.val i) := by
  cases i with
  | zero => exact (ranks p h P.property.1).1
  | succ i => exact (ranks p h (P.property.2 i)).1

theorem descent (P : Branch x) (i : ℕ) :
    f (P.val (i+1)) ≤ f (ell (P.val i)) ∧ f (ell (P.val i)) ≤ f (P.val i) :=
  ⟨(ranks p h (P.property.2 i)).2,at_node p h P i⟩

theorem persistent_unique (P Q : Branch x) (a : ∀ i, f (P.val i) = f x)
    (b : ∀ i, f (Q.val i) = f x) : P = Q := by
  apply Subtype.ext
  funext i
  induction i with
  | zero => exact same_last p h P.property.1 (a 0) Q.property.1 (b 0)
  | succ i ih =>
    have t := Q.property.2 i
    rw [← ih] at t
    have l := descent p h P i
    have e := l.1.antisymm (l.2.trans_eq ((a i).trans (a (i+1)).symm))
    exact same_last p h (P.property.2 i) e t ((b (i+1)).trans ((a (i+1)).symm.trans e))

end Dissertation.Phase2.Paths
