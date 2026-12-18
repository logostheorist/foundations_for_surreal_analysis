import SurrealAnalysis.Atomic.P2SignAtomicLevel

/-! Consequences of the monomial exponential formula. On positive
infinite inputs the exponential dominates every integer multiple. -/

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
open Dissertation.B045 Dissertation.B047
open Dissertation.LeaderGraph
open Dissertation.GroundDiagram (left_bound)
open Cuesta (ind ind_spec ind_le_iff omega_pos omega_nsmul)

theorem ind_large (p : Large x) : 0 < ind x := by
  by_contra! t
  have r := (ind_le_iff p.pos.ne').mp t
  rw [Dissertation.CutReview.om_zero] at r
  obtain ⟨n,w⟩ := r
  rw [abs_of_pos p.pos,abs_one,mul_one] at w
  exact (p n).not_le (w.trans_eq (low_nat n).symm)

theorem scale_large (p : 0 < x) : Large (omegaMap x) := by
  intro n
  have t := Cuesta.omega_multiple_lt p n
  rwa [Dissertation.CutReview.om_zero,one_mul,← low_nat] at t

theorem dom_pow (d : Dom x y) (n : ℕ) : Dom (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Dom.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact times ih d

theorem mul_le_of_dom (p : 0 < x) (q : 0 < y) (d : Dom x y) :
    ∃ n, x ≤ low (n+1) * y := by
  obtain ⟨n,w⟩ := d
  rw [abs_of_pos p,abs_of_pos q] at w
  refine ⟨n,?_⟩
  rw [low_nat,Nat.cast_succ,add_mul,one_mul]
  exact w.trans (le_add_of_nonneg_right q.le)

theorem dom_of_mul_le (p : 0 < x) (q : 0 < y) (n : ℕ) (w : x ≤ low n * y) : Dom x y := by
  refine ⟨n,?_⟩
  rwa [abs_of_pos p,abs_of_pos q,← low_nat]

namespace Inputs
variable (s : Inputs e l)
include s

theorem tiny (p : Large x) : ¬ Dom (e x) x := by
  let c := ind x
  have pc : 0 < c := ind_large p
  obtain ⟨m,w⟩ := mul_le_of_dom (omega_pos c) p.pos (ind_spec p.pos.ne').2
  intro bad
  have r := s.mono.monotone w
  rw [s.scale c pc,s.exp_int] at r
  have d := (posDom (omega_pos _).le r).trans
    (dom_pow (bad.trans (ind_spec p.pos.ne').1) (m+1))
  rw [← omega_nsmul] at d
  have v : ind c < Growth.g c :=
    left_bound Growth.g_canonical pc (ind_spec pc.ne')
  apply scale_order _ d
  rw [nsmul_eq_mul]
  by_contra! b
  apply scale_order v
  exact (dom_of_mul_le (omega_pos _) pc (m+1) (by rw [low_nat]; exact b)).trans
    (ind_spec pc.ne').1

theorem exp_huge (p : Large x) (n : ℕ) : low n * x < e x :=
  lt_of_not_ge fun t => s.tiny p (dom_of_mul_le (s.exp_pos _) p.pos n t)

theorem exp_high (p : Large x) : x < e x := by
  simpa only [Pair.unit_low,one_mul] using s.exp_huge p 1

theorem lower_log (p : Large x) : l x < x := by
  have t := s.exp_high (s.large_log p)
  rwa [s.exp_log p.pos] at t

theorem up_strict (p : Large x) : StrictMono (fun n : ℕ => e^[n] x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact s.exp_high (s.large_up p n)

theorem log_shift (p : Large x) (n : ℕ) : l^[n] (e x) = e (l^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' l,Function.iterate_succ_apply' l n x,
      ih,s.log_exp,s.exp_log (s.large_down p n).pos]

theorem exp_far (p : Large x) : s.levels.Far x (e x) := by
  rintro ⟨n,k⟩
  change Pair.upper e l (n+1) k x < e x
  rw [Pair.upper,s.adj (s.large_exp p),s.log_shift p]
  exact s.exp_huge (s.large_down p _) _

end Inputs
end Dissertation.Phase2.Signs.Atomic
