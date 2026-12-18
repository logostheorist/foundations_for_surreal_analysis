import SurrealAnalysis.Atomic.P2SignAtomicOmission

/-! The lambda successor law on arbitrary inputs. The inverse-log step
preserves precisely the needed prefix because the next level exceeds
every positive integer power of the preceding one. -/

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
open Growth (h g h_canonical h_strict right_inv)
open Cuesta (ind ind_spec omega_pos)
open Arithmetic (sum_uniform)
open Dissertation.B045 (Dom Scale)
local notation "W" => omegaMap

theorem omega_reflect (t : Extends (W x) (W y)) : Extends x y := by
  rcases eq_or_ne (W x) (W y) with p|p
  · have e := Dissertation.CutReview.om_strict.injective p
    subst y
    exact ⟨le_rfl,fun _ _ => rfl⟩
  exact (Cuesta.omega_prior_iff.mp ⟨t,p⟩).1

theorem h_reflect (p : 0 < x) (q : Extends y (g x)) (r : ¬ Dom (W y) x) :
    Extends (h y) x := by
  have w := canonical_interval.mpr q
  apply simplest (h_canonical y)
  constructor
  · rintro _ (rfl|⟨z,t,rfl⟩)
    · exact p
    exact (h_strict (w.1 _ t)).trans_eq (right_inv x p)
  rintro _ (⟨z,t,rfl⟩|⟨n,rfl⟩)
  · exact (right_inv x p).symm.trans_lt (h_strict (w.2 _ t))
  rw [← abs_of_pos p]
  exact Scale.tiny_part (d := (Dissertation.B047.onto y).choose) r n

namespace Inputs
variable (s : Inputs e l)

include s in
theorem atom_exp (p : LogAtomic l x) : LogAtomic l (e x) := by
  refine ⟨s.large_exp p.1,?_⟩
  rintro (_|n)
  · obtain ⟨a,t⟩ := p.2 0
    change x = W a at t
    have k := ind_large p.1
    rw [t,Cuesta.ind_omega] at k
    exact ⟨W (g a),by change e x = _; rw [t,s.scale _ k]⟩
  rw [Function.iterate_succ_apply l,s.log_exp]
  exact p.2 n

include s in
theorem atom_log (p : LogAtomic l x) : LogAtomic l (l x) :=
  ⟨s.large_log p.1,fun n => by rw [← Function.iterate_succ_apply]; exact p.2 (n+1)⟩

theorem power_separation (p : 0 < x) (w : s.levels.Far (W x) (W (W y))) :
    ¬ Dom (W y) x := by
  intro t
  obtain ⟨k,m⟩ := mul_le_of_dom (omega_pos _) p t
  have a := Dissertation.CutReview.om_strict.monotone m
  rw [low_nat,← nsmul_eq_mul,Cuesta.omega_nsmul] at a
  have b := w (0,k)
  change e (low (k+1) * l (W x)) < W (W y) at b
  rw [s.exp_int,s.exp_log (omega_pos _)] at b
  exact b.not_le a

theorem log_prefix (q : x < y)
    (t : Extends (s.lambda y) (e (s.lambda x))) : Extends (l (s.lambda y)) (s.lambda x) := by
  let a := ind (s.lambda x)
  let b := ind (ind (s.lambda y))
  have p : 0 < a := ind_large (s.levels.large x)
  have u : s.lambda x = W a := s.lambda_first _
  have v : s.lambda y = W (W b) := s.lambda_double _
  have w : s.levels.Far (s.lambda x) (s.lambda y) := s.levels.spaced q
  rw [u,v] at w
  rw [u,v,s.scale _ p] at t
  rw [u,v,s.log_double]
  exact Cuesta.omega_prefix
    (h_reflect p (omega_reflect (omega_reflect t)) (s.power_separation p w))

theorem shift (x : Surreal.{u}) : s.lambda (x+1) = e (s.lambda x) := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    obtain ⟨z,v⟩ := s.lambda_iff.mpr (s.atom_exp (s.lambda_atomic x))
    have b : Between (Arithmetic.sum (canonical x) ⟨{0},∅⟩ x 1) z := by
      constructor
      · rintro _ (⟨u,t,rfl⟩|⟨_,rfl,rfl⟩)
        · apply s.levels.strict.lt_iff_lt.mp
          change s.lambda _ < s.lambda _
          rw [v,ih _ (prior_shorter t.1)]
          exact s.mono (s.levels.strict t.2)
        simp only [add_zero]
        apply s.levels.strict.lt_iff_lt.mp
        change s.lambda _ < s.lambda _
        rw [v]
        exact s.exp_high (s.levels.large _)
      rintro _ (⟨u,t,rfl⟩|⟨_,q,rfl⟩)
      · apply s.levels.strict.lt_iff_lt.mp
        change s.lambda _ < s.lambda _
        rw [v,ih _ (prior_shorter t.1)]
        exact s.mono (s.levels.strict t.2)
      exact False.elim q
    have r := s.levels.extends_rep
      (simplest (sum_uniform (canonical_presents x) Growth.unit_cut) b)
    change Extends (s.lambda (x+1)) (s.lambda z) at r
    rw [v] at r
    have p := s.log_prefix (lt_add_one _) r
    obtain ⟨t,w⟩ := s.lambda_iff.mpr (s.atom_log (s.lambda_atomic (x+1)))
    rw [← w] at p
    have j := s.levels.prefix_iff.mpr p
    have k : e (s.lambda t) = s.lambda (x+1) := by
      rw [w,s.exp_log (s.levels.large _).pos]
    by_cases d : t = x
    · exact d ▸ k.symm
    have a := (ih t (prior_shorter ⟨j,d⟩)).trans k
    exact False.elim (d (add_right_cancel (s.levels.strict.injective a)))

end Inputs
end Dissertation.Phase2.Signs.Atomic
