import SurrealAnalysis.Atomic.P2SignAtomicExp

/-! Actual kappa recursion over a supplied exponential pair.
The first nonzero value is computed without assuming a lambda map. -/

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

namespace Pair
variable (s : Pair e l)

def expLog : Family.{u} ℕ where
  base n := e^[n] 0
  up n := e^[n]
  down n := l^[n]
  finite := s.finite
  cofinal := s.cofinal
  rise n _ p := s.large_up p n
  fall n _ p := s.large_down p n
  mono n _ _ _ _ p := (s.mono.iterate n).monotone p
  adj n _ _ _ p := s.adj p n
  init _ _ := ⟨0,le_rfl⟩
  comp i j x _ := ⟨i+j,(Function.iterate_add_apply e i j x).symm.le⟩

abbrev kappa := s.expLog.rep

theorem k_cut : KCut e l s.kappa := s.expLog.good

theorem k_uniform {A : Sides.{u}} (p : Presents A x) :
    Presents (kSides e l s.kappa A) (s.kappa x) := s.expLog.uniform p

theorem k_logs : InfiniteLogs s.kappa l :=
  fun _ n => (s.large_down (s.expLog.large _) n).pos

theorem k_zero : s.kappa 0 = ι omega0 := s.expLog.initial

theorem k_far (t : x < y) (n : ℕ) : s.kappa x < l^[n] (s.kappa y) :=
  (s.adj (s.expLog.large _) n).mp (s.expLog.spaced t n)

theorem k_neg (a : Ordinal.{u}) : Presents (negativeSides l s.kappa a) (s.kappa (-ι a)) :=
  negative_cut s.k_cut s.finite s.cofinal _

theorem k_decreasing : StrictAnti (fun a => s.kappa (-ι a)) :=
  fun _ _ p => s.expLog.strict (neg_lt_neg (toSurreal.strictMono p))

theorem k_coinitial (p : Large y) : ∃ a, s.kappa (-ι a) < y := by
  obtain ⟨x,t⟩ := s.expLog.covers p
  obtain ⟨n,u⟩ := t.2.1
  have d : -ι (succ (length (-x))) < x := by
    have q := (le_length (-x)).trans_lt (toSurreal.strictMono (lt_succ _))
    exact neg_lt.mp q
  exact ⟨_,(s.k_far d n).trans_le ((s.mono.iterate n).le_iff_le.mp
    (by rw [s.cancel_right (s.expLog.large x) n]; exact u))⟩

end Pair

namespace Inputs
variable (s : Inputs e l)

theorem kappa_bounds : Bounds s.kappa :=
  k_bounds s.analytic s.k_logs s.k_cut s.expScale s.expLog.strict s.k_zero
    (fun _ _ t => s.expLog.spaced t 1)

theorem kappa_rank : Calibrated s.kappa := s.kappa_bounds.calibration

include s

theorem orbit (n : ℕ) : ∃ r : Ordinal.{u}, 0 < r ∧ e^[n] (ι omega0) = ι (omega0 ^ r) := by
  induction n with
  | zero => exact ⟨1,zero_lt_one,by rw [opow_one]; rfl⟩
  | succ n ih =>
    obtain ⟨r,p,t⟩ := ih
    refine ⟨omega0 ^ onOrd r,opow_pos _ omega0_pos,?_⟩
    rw [Function.iterate_succ_apply',t,s.expScale.formula r p]

theorem cofinal_orbit (a : Ordinal.{u}) (t : a < eps 0) : ∃ n : ℕ, ι a < e^[n] (ι omega0) := by
  induction a using Ordinal.induction with
  | h a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with rfl|p
    · exact ⟨0,toSurreal.strictMono omega0_pos⟩
    have b : log omega0 a < a := (lt_opow_iff_log_lt one_lt_omega0 p.ne').mp
      (Dissertation.GroundDiagram.below_first t)
    obtain ⟨n,u⟩ := ih _ b (b.trans t)
    obtain ⟨r,q,w⟩ := s.orbit n
    rw [w] at u
    refine ⟨n+1,?_⟩
    rw [Function.iterate_succ_apply',w,s.expScale.formula r q]
    apply toSurreal.strictMono
    apply (lt_opow_succ_log_self one_lt_omega0 a).trans_le
    exact w_normal.monotone ((succ_le_of_lt (toSurreal.lt_iff_lt.mp u)).trans
      (w_normal.monotone (s.expScale.ge r q)))

theorem kappa_one : s.kappa 1 = ι (eps 0) := by
  have upper : length (s.kappa 1) ≤ eps 0 := by
    apply s.kappa_bounds.upper
    intro y p
    rw [← emb_unit] at p
    have e0 := lt_one_iff_zero.mp ((prior_shorter p).trans_eq (length_ordinal _))
    rw [prior_ordinal p,e0,Dissertation.B049.emb_zero,s.k_zero,length_ordinal]
    exact omega_lt_eps _
  refine le_antisymm ((le_length _).trans (toSurreal.monotone upper)) ?_
  have lower : eps 0 ≤ length (s.kappa 1) := by
    by_contra! bad
    obtain ⟨n,t⟩ := s.cofinal_orbit _ bad
    have z : e^[n] (s.kappa 0) < s.kappa 1 := s.expLog.spaced zero_lt_one n
    rw [s.k_zero] at z
    exact (t.trans z).not_le (le_length _)
  rw [← emb_unit,k_ordinal s.k_cut]
  simpa only [length_ordinal,emb_unit] using toSurreal.monotone lower

end Inputs
end Dissertation.Phase2.Signs.Atomic
