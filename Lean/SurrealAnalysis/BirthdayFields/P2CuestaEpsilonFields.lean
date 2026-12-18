import SurrealAnalysis.BirthdayFields.P2CuestaTailSupport

/-! Every epsilon-height birthday field is real closed in the sense of
ordered algebraic maximality. We first handle the earliest missing prefix.
The general case follows from polynomial sign transfer at such prefixes. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

open Dissertation.B045 Dissertation.B047
open Dissertation.B045.Scale (coeff active)
open Ordinal _root_.Order
open scoped Classical NaturalOps
open Dissertation.Phase2.Summation
variable {D : Ordinal.{u}} {d e f : Scale.{u}}

open Polynomial
open Dissertation.Phase2.Witness.Hull (Over RootClosed all_coeff)
variable {p q : Polynomial Surreal.{u}} {i j : ℕ} {a b : Surreal.{u}}

universe v

theorem last_term (k : ∀ d ∈ active x, e.val ≤ d.val) :
    x = e.weak.trunc x + e.val * real (Scale.coeff x e) := by
  have t : e.strict.trunc x = x := by
    apply Scale.coeff_injective
    funext d
    rw [Scale.strict_coeff]
    split
    · rfl
    next l => exact (not_ne_iff.1 (fun n => l (k d (d.nonzero_iff.1 n)))).symm
  rw [← term_eq,Scale.term,t,add_comm (e.weak.trunc x),sub_add_cancel]

theorem first_scale (h : omega0 ^ D = D) (s : First (Facts.epsilonField h) x)
    (n : p ≠ 0) (o : Over (Facts.epsilonField h : Set Surreal) p)
    (r : p.eval x = 0) (m : e ∈ active x) : e.val ∈ Facts.epsilonField h := by
  let y := e.weak.trunc x
  have b : y ∈ Facts.epsilonField h := s _ (before_order m)
  have t : taylor y p ≠ 0 := fun u => n (taylor_injective y (u.trans (map_zero _).symm))
  have err : x-y ≠ 0 := sub_ne_zero.mpr (before_order m).2.symm
  have i := algebraic_index h (over_taylor o b) t err ((taylor_eval_sub y p x).trans r)
  have eq : ind (x-y) = power e :=
    (ind_neg err).symm.trans ((congrArg ind (neg_sub x y)).trans (before_error m).2)
  rw [eq] at i
  rw [← scale_value]
  exact omega_mem h i

theorem first_root (h : omega0 ^ D = D) (s : First (Facts.epsilonField h) x)
    (n : p ≠ 0) (o : Over (Facts.epsilonField h : Set Surreal) p)
    (r : p.eval x = 0) : x ∈ Facts.epsilonField h := by
  let E := Facts.epsilonField h
  by_cases z : x = 0
  · exact z.symm ▸ E.zero_mem
  have scale : ∀ e ∈ active x, e.val ∈ E := fun _ m => first_scale h s n o r m
  by_cases finite : ∃ e ∈ active x, ∀ d ∈ active x, e.val ≤ d.val
  · obtain ⟨e,m,k⟩ := finite
    rw [last_term k]
    exact E.add_mem (s _ (before_order m)) (E.mul_mem (scale _ m) (scalar_mem h _))
  push_neg at finite
  obtain ⟨e,m,q,b,t⟩ := tail_linear n z r o finite
  exact tail_contained h m (s _ (before_order m)) (scale _ m) b t

variable {F : Subfield Surreal.{u}}

theorem first_root_transfer (f : Initial F)
    (g : ∀ x, First F x → ∀ p : Polynomial Surreal.{u}, p ≠ 0 →
      Over (F : Set Surreal) p → p.eval x = 0 → x ∈ F) : RootClosed F := by
  intro p n o y r
  obtain ⟨q,rfl⟩ := (mem_lifts _).1 (Witness.Hull.over_iff.1 o)
  have nz : q ≠ 0 := by rintro rfl;exact n (Polynomial.map_zero _)
  rw [eval_map] at r
  by_contra ny
  obtain ⟨x,b,nx,s⟩ := first_missing ny
  have no (u : F[X]) (ne : u ≠ 0) (z : u.eval₂ F.subtype x = 0) : False := by
    apply nx
    apply g x s (u.map F.subtype) (map_ne_zero ne) _
    · rwa [eval_map]
    · intro i _
      rw [coeff_map]
      exact (u.coeff i).property
  have independent (k : ℕ) : x^(k+1) ∉ values F x k := by
    rintro ⟨u,t,e⟩
    have l : (X : F[X])^(k+1) - u ≠ 0 := by
      intro d
      have v := congrArg natDegree (sub_eq_zero.1 d)
      rw [natDegree_X_pow] at v
      omega
    exact no _ l (by rw [eval₂_sub,eval₂_X_pow,e,_root_.sub_self])
  have a := agree_through f s (prefix_matches f b nx) (fun _ _ k => k) q.natDegree
    (fun k _ => independent k)
  exact no _ nz ((agree_zero q a).2 r)

theorem epsilon_roots (h : omega0 ^ D = D) : RootClosed (Facts.epsilonField h) :=
  first_root_transfer (epsilon_initial h) (fun _ s _ n o r => first_root h s n o r)

theorem epsilon_real_closed (h : omega0 ^ D = D) : OrderedClosed.{v} (Facts.epsilonField h) :=
  maximal_of_initial (epsilon_initial h) (epsilon_roots h)

end Dissertation.Phase2.Cuesta.Ehrlich
