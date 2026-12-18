import SurrealAnalysis.Nested.P2NestedRank

/-! Leading signs and the precise predecessors of a single term. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested Dissertation.GeneralRank
open Scale (coeff active)
open scoped Classical
variable {x y z : Surreal.{u}} {e d : Scale.{u}} {r : ℝ} {L : Scale.{u} → Surreal.{u}}

theorem leading_sign (h : coeff x e ≠ 0) (b : ∀ d : Scale.{u}, e.val < d.val → coeff x d = 0) :
    0 < x ↔ 0 < coeff x e := by
  have a : Above e x 0 := fun d l => (b d l).trans (coeff_zero d).symm
  constructor
  · intro p
    exact lt_of_le_of_ne ((coeff_zero e).symm.trans_le (monotone_coeff (e := e) (fun d l => (a d l).symm) p.le)) h.symm
  · exact fun p => compare_coeff (fun d l => (a d l).symm) ((coeff_zero _).trans_lt p)

theorem trunc_sign (n : x ≠ 0) (t : Truncation x y) : 0 < x ↔ 0 < y := by
  obtain ⟨d,ne,h,u⟩ := Scale.first_nonzero n
  have c := agreement.mp t d (d.nonzero_iff.mp ne)
  have e := c d le_rfl
  rw [← u,e]
  exact (leading_sign (e ▸ ne) (fun b l => (c _ l.le).symm.trans (h _ l))).symm

theorem scalar_at (e : Scale.{u}) (r : ℝ) :
    coeff (e.val * real r) e = r := by rw [← pure_eq,pure_coeff,if_pos rfl]

theorem scalar_ne (e : Scale.{u}) (h : r ≠ 0) : e.val * real r ≠ 0 := by
  intro eq
  exact h ((scalar_at e _).symm.trans ((congrArg (fun x => coeff x e) eq).trans (coeff_zero e)))

theorem sign_ne (r : ℝ) : sgn r ≠ 0 := by unfold sgn;split <;> simp

theorem pivot_sign (a : Pivot x y d e r) (h : r ≠ 0) : 0 < x ↔ 0 < y := by
  rcases a with ⟨t,l,_,m⟩
  by_cases q : d.weak.trunc x = 0
  · have p : e.weak.trunc y = 0 := t.symm.trans q
    have upper {z : Surreal.{u}} {b : Scale.{u}} (hz : b.weak.trunc z = 0) :
        ∀ k : Scale.{u}, b.val < k.val → coeff z k = 0 := by
      intro k hk
      have c := Scale.weak_coeff z b k
      rw [hz,coeff_zero,if_pos hk] at c
      exact c.symm
    rw [leading_sign (show coeff x d ≠ 0 by rw [l]; exact sign_ne _) (upper q),
      leading_sign (show coeff y e ≠ 0 by rwa [m]) (upper p),l,m]
    unfold sgn
    split <;> simp [*]
  · have k := trunc_sign q (show Truncation (d.weak.trunc x) x from ⟨d,rfl⟩)
    exact k.symm.trans (trunc_sign q ⟨e,t.symm⟩)

theorem related_sign (h : related L x y) (n : x ≠ 0) : 0 < x ↔ 0 < y := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero => exact trunc_sign n hk
  | succ k =>
    obtain ⟨d,e,r,_,_,ne,b,_⟩ := hk
    exact pivot_sign (pivot_iff.mpr b) ne

theorem pure_related {E : Surreal.{u} → Surreal.{u}} (p : ExpData E)
    (h : related p.logScale x y) (k : PurelyInfinite y) : PurelyInfinite x := by
  obtain ⟨n,g⟩ := h
  cases n with
  | zero => exact pure_downward g k
  | succ n =>
    obtain ⟨d,e,r,a,_,ne,s,b⟩ := g
    obtain ⟨_,_,c,m⟩ := pivot_iff.mpr s
    have u := pure_iff.mp k e (e.nonzero_iff.mp (by rwa [m]))
    have v : 0 < p.logScale e := p.increasing.lt_iff_lt.mp (by rwa [p.zero,p.exp_log])
    have w := (related_sign ⟨n,b⟩ a.2).mpr v
    have j : 1 < d.val := by simpa only [p.zero,p.exp_log] using p.increasing w
    apply pure_iff.mpr
    intro f hf
    have g := Scale.strict_coeff x d f
    rw [c] at g
    split at g
    next k => exact j.trans_le k
    next => exact ((f.nonzero_iff.mpr hf) g).elim

theorem single_trunc (t : Truncation x (e.val * real r)) (nx : x ≠ 0) :
    x = e.val * real r := by
  obtain ⟨b,h⟩ := t
  apply Scale.coeff_injective
  funext d
  rw [← h,Scale.weak_coeff,← pure_eq,pure_coeff]
  by_cases l : b.val < e.val
  · split
    · rfl
    next k => rw [if_neg (fun eq => k (l.trans_eq eq))]
  · apply False.elim
    apply nx
    rw [← h]
    apply Scale.coeff_injective
    funext g
    rw [Scale.weak_coeff,← pure_eq,pure_coeff,coeff_zero]
    split
    next u => exact if_neg fun eq => l (u.trans_eq eq.symm)
    · rfl

theorem single_step {z' : Scale.{u}} {r' : ℝ} (h : Pivot x (e.val * real r) d z' r') (ne : r' ≠ 0) :
    z' = e ∧ r' = r ∧ x = d.val * real (sgn r) := by
  obtain ⟨t,b,c,m⟩ := h
  rw [← pure_eq,pure_coeff] at m
  split at m
  next u =>
    have eq := Scale.ext_val u
    subst z'
    subst r'
    have hz : e.weak.trunc (e.val * real r) = 0 := by
      rw [← pure_eq]
      exact e.weak.trunc_zero (pure_dom _ _)
    refine ⟨rfl,rfl,c.symm.trans ?_⟩
    rw [segment,t,hz,b,zero_add]
  next => exact (ne m.symm).elim

theorem single_pred (h : related L x (e.val * real r)) (nx : x ≠ 0) :
    x = e.val * real r ∨ ∃ d : Scale.{u}, x = d.val * real (sgn r) ∧
      (PurelyInfinite (L d) ∧ L d ≠ 0) ∧ (PurelyInfinite (L e) ∧ L e ≠ 0) ∧ related L (L d) (L e) := by
  obtain ⟨n,p⟩ := h
  cases n with
  | zero => exact Or.inl (single_trunc p nx)
  | succ n =>
    obtain ⟨d,f,q,a,b,ne,w,m⟩ := p
    obtain ⟨rfl,rfl,u⟩ := single_step (pivot_iff.mpr w) ne
    exact Or.inr ⟨_,u,a,b,n,m⟩

theorem scale_pred (h : related L x e.val) (nx : x ≠ 0) :
    ∃ d : Scale.{u}, x = d.val ∧ (x = e.val ∨
      (PurelyInfinite (L d) ∧ L d ≠ 0) ∧ (PurelyInfinite (L e) ∧ L e ≠ 0) ∧
      related L (L d) (L e)) := by
  have h' : related L x (e.val * real 1) := by simpa using h
  rcases single_pred h' nx with u|⟨d,u,a,b,v⟩
  · rw [map_one,mul_one] at u
    exact ⟨_,u,Or.inl u⟩
  · exact ⟨d,by simpa [sgn] using u,Or.inr ⟨a,b,v⟩⟩

end Dissertation.Phase2.Truncations
