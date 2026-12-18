import SurrealAnalysis.Atomic.P2SignLambda

/-! Propagate the needed part of simplicity through the logarithm.
The g map need only preserve a prefix under a dominance hypothesis.
There is no assumption that g or exp preserves simplicity globally. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Dissertation.B025 (Extends Separated stage_small small_value simplest canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
local notation "ι" => Ordinal.toSurreal
variable {e l : Unary.{u}} {x y z : Surreal.{u}}
open Dissertation.B045 (Dom)
open Dissertation.B047 (posDom)
open Dissertation.LeaderGraph (leader_exists scale_order)
open Dissertation.GroundDiagram (left_bound)
open Growth (g h g_canonical h_canonical g_strict)
open Cuesta (ind ind_spec omega_first omega_prefix)
local notation "W" => omegaMap

def Controlled (a b : Surreal.{u}) := 0 < b ∧ Extends b a ∧ ¬ Dom (W (g a)) b

theorem controlled_index (p : 0 < x) : Controlled x (W (ind x)) := by
  have t := ind_spec p.ne'
  exact ⟨Cuesta.omega_pos _,omega_first p t,scale_order (left_bound g_canonical p t)⟩

theorem controlled_prefix (p : 0 < x) (q : Controlled x y) : Extends (g y) (g x) := by
  obtain ⟨c,t,w⟩ := g_canonical _ q.1
  have z := canonical_interval.mpr q.2.1
  apply simplest w
  constructor
  · rintro v (r|⟨a,l,a0,rfl⟩)
    · rw [Set.mem_singleton_iff.mp r]
      by_contra! high
      exact q.2.2 ((Cuesta.omega_dom.mpr high).trans t.2)
    exact g_strict a0 (z.1 _ l)
  rintro _ ⟨a,r,rfl⟩
  exact g_strict p (z.2 _ r)

theorem controlled_lift (p : 0 < x) (q : Controlled x y) :
    Controlled (W (g x)) (W (g y)) := by
  have t : y < W (g x) := lt_of_not_ge fun k => q.2.2 (posDom (Cuesta.omega_pos _).le k)
  exact ⟨Cuesta.omega_pos _,omega_prefix (controlled_prefix p q),scale_order (g_strict q.1 t)⟩

namespace Inputs
variable (s : Inputs e l)

def MinimalPower (x : Surreal.{u}) :=
  Large x ∧ ∀ a b, x = W a → Controlled a b → s.levels.Same x (W b) → x = W b

theorem minimal_lambda (x : Surreal.{u}) : s.MinimalPower (s.lambda x) := by
  refine ⟨s.levels.large _,?_⟩
  intro a b t v k
  apply antisymm (s.levels.representatives.simple x _ ⟨scale_large v.1,k⟩)
  change Extends _ (s.lambda x)
  rw [t]
  exact omega_prefix v.2.1

theorem minimal_double (p : s.MinimalPower x) (w : x = W y) :
    x = W (W (ind y)) := by
  have r : 0 < y := by
    have t := ind_large p.1
    rwa [w,Cuesta.ind_omega] at t
  apply p.2 _ _ w (controlled_index r)
  rw [w]
  exact s.level_arch r (Cuesta.omega_pos _) (ind_spec r.ne')

include s in
theorem log_double (x : Surreal.{u}) : l (W (W x)) = W (h x) := by
  have w := s.scale _ (Dissertation.Inverse.h_positive h_canonical x)
  rw [Growth.left_inv] at w
  rw [← w,s.log_exp]

theorem minimal_next (p : s.MinimalPower x) (w : x = W y) :
    s.MinimalPower (l x) ∧ ∃ a, l x = W a := by
  refine ⟨⟨s.large_log p.1,?_⟩,h (ind y),by rw [s.minimal_double p w,s.log_double]⟩
  intro a b t v k
  have r : 0 < a := by
    have c := ind_large (s.large_log p.1)
    rwa [t,Cuesta.ind_omega] at c
  have eq : x = W (W (g a)) := by
    rw [← s.scale _ r,← t,s.exp_log p.1.pos]
  apply s.mono.injective
  rw [s.exp_log p.1.pos,s.scale _ v.1]
  apply p.2 _ _ eq (controlled_lift r v)
  have d : s.levels.Same (e (l x)) (e (W b)) :=
    ⟨s.reaches_raise k.1,s.reaches_raise k.2⟩
  rwa [s.exp_log p.1.pos,s.scale _ v.1] at d

theorem lambda_logs (x : Surreal.{u}) (n : ℕ) :
    s.MinimalPower (l^[n] (s.lambda x)) ∧ ∃ a, l^[n] (s.lambda x) = W a := by
  induction n with
  | zero => exact ⟨s.minimal_lambda _,_,s.lambda_first x⟩
  | succ n ih =>
    obtain ⟨m,a,t⟩ := ih
    rw [Function.iterate_succ_apply']
    exact s.minimal_next m t

theorem lambda_atomic (x : Surreal.{u}) : LogAtomic l (s.lambda x) :=
  ⟨s.levels.large _,fun n => (s.lambda_logs x n).2⟩

theorem double_logs (x : Surreal.{u}) (n : ℕ) :
    ∃ a, l^[n] (s.lambda x) = W (W a) := by
  obtain ⟨p,y,t⟩ := s.lambda_logs x n
  exact ⟨_,s.minimal_double p t⟩

include s in
theorem atomic_unique (p : LogAtomic l x) (q : LogAtomic l y) (t : Level l x y) : x = y := by
  obtain ⟨n,a,b⟩ := t
  obtain ⟨u,r⟩ := p.2 n
  obtain ⟨v,w⟩ := q.2 n
  rw [r,w] at a b
  have eq := le_antisymm (Cuesta.omega_dom.mp a) (Cuesta.omega_dom.mp b)
  exact (s.cancel_right p.1 n).symm.trans ((congrArg (e^[n]) (by rw [r,w,eq])).trans
    (s.cancel_right q.1 n))

theorem lambda_iff : x ∈ Set.range s.lambda ↔ LogAtomic l x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact s.lambda_atomic _
  intro p
  obtain ⟨a,t⟩ := s.levels.covers p.1
  exact ⟨a,s.atomic_unique (s.lambda_atomic a) p
    ((s.level_iff (s.levels.large _) p.1).mpr t.2)⟩

theorem kappa_in_lambda (x : Surreal.{u}) : s.kappa x ∈ Set.range s.lambda := by
  have t := s.expLog.large x
  obtain ⟨a,p⟩ := s.levels.covers t
  have u := s.levels.large a
  have w := (s.expLog_iff u t).mp (s.level_refines u t ((s.level_iff u t).mpr p.2))
  exact ⟨a,antisymm (s.levels.representatives.simple a _ p)
    (s.expLog.representatives.simple x _ ⟨u,s.expLog.same_symm w⟩)⟩

theorem kappa_atomic (x : Surreal.{u}) : LogAtomic l (s.kappa x) :=
  s.lambda_iff.mp (s.kappa_in_lambda x)

theorem kappa_logs (x : Surreal.{u}) (n : ℕ) :
    ∃ a, l^[n] (s.kappa x) = W (W a) := by
  obtain ⟨y,t⟩ := s.kappa_in_lambda x
  rw [← t]
  exact s.double_logs y n

end Inputs
end Dissertation.Phase2.Signs.Atomic
