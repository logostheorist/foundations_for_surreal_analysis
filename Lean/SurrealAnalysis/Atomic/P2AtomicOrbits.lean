import SurrealAnalysis.Atomic.P2AtomicProxy
import SurrealAnalysis.Atomic.P2ExpPair
import SurrealAnalysis.Exponential.P2ExpScaleLaw

/-! Only the scale law and the native exp-log pair are needed for these
instances of the controlled-prefix argument. No epsilon closure input. -/
noncomputable section
universe u
namespace Dissertation.Phase2.AtomicAdmission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Compounds.Syntax Cuesta
open scoped Dissertation.Phase2.Cuesta Classical
local notation "W" => omegaMap
variable {x y z : Surreal.{u}} {A : Sides.{u}}
open Signs.Atomic (Large Controlled controlled_index controlled_lift ind_large scale_large low_nat)
open Signs.Atomic.Concrete (native_pair dominates)
open Compounds.Exponential (candidate logValue scale_law log_double_omega generated_candidate taylor_bounds)
local notation "E" => candidate
local notation "L" => logValue


def Minimal (x : Surreal.{u}) :=
  Large x ∧ ∀ a b, x = W a → Controlled a b → native_pair.levels.Same x (W b) → x = W b

theorem first_minimal (x : Surreal.{u}) : Minimal (native_pair.lambda x) := by
  refine ⟨native_pair.levels.large _,?_⟩
  intro a b t v k
  apply Signs.Atomic.antisymm (native_pair.levels.representatives.simple x _ ⟨scale_large v.1,k⟩)
  change Extends _ (native_pair.lambda x)
  rw [t]
  exact omega_prefix v.2.1

theorem double_form (p : Minimal x) (w : x = W y) : x = W (W (ind y)) := by
  have r : 0 < y := by
    have t := ind_large p.1
    rwa [w,ind_omega] at t
  apply p.2 _ _ w (controlled_index r)
  rw [w]
  exact native_pair.level_arch r (omega_pos _) (ind_spec r.ne')

theorem advance (p : Minimal x) : Minimal (L x) := by
  refine ⟨native_pair.large_log p.1,?_⟩
  intro a b t v k
  have r : 0 < a := by
    have c := ind_large (native_pair.large_log p.1)
    rwa [t,ind_omega] at c
  have eq : x = W (W (Signs.Growth.g a)) := by
    rw [← scale_law _ r,← t,native_pair.exp_log p.1.pos]
  apply native_pair.mono.injective
  rw [native_pair.exp_log p.1.pos,scale_law _ v.1]
  apply p.2 _ _ eq (controlled_lift r v)
  have d : native_pair.levels.Same (E (L x)) (E (W b)) :=
    ⟨native_pair.reaches_raise k.1,native_pair.reaches_raise k.2⟩
  rwa [native_pair.exp_log p.1.pos,scale_law _ v.1] at d

theorem orbit (x : Surreal.{u}) (n : ℕ) :
    Minimal (L^[n] (native_pair.lambda x)) ∧ ∃ a, L^[n] (native_pair.lambda x) = W (W a) := by
  induction n with
  | zero =>
    have k := first_minimal x
    exact ⟨k,_,double_form k (native_pair.lambda_first x)⟩
  | succ n ih =>
    obtain ⟨m,a,t⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨advance m,_,double_form (advance m) (by rw [t,log_double_omega])⟩

theorem raises (p : Large x) (n : ℕ) : L^[n] (E x) = E (L^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' L,Function.iterate_succ_apply' L n x,
      ih,native_pair.log_exp,native_pair.exp_log (native_pair.large_down p n).pos]

theorem reaches (q : Large y) (t : native_pair.levels.Reaches x y) : native_pair.expLog.Reaches x y := by
  obtain ⟨⟨n,k⟩,v⟩ := t
  refine ⟨1,v.trans ?_⟩
  change Signs.Atomic.Pair.upper E L (n+1) k y ≤ E y
  apply le_of_lt
  rw [Signs.Atomic.Pair.upper,native_pair.adj (native_pair.large_exp q),raises q,low_nat]
  exact dominates (native_pair.large_down q _) _

theorem kappa_level (x : Surreal.{u}) : native_pair.kappa x ∈ Set.range native_pair.lambda := by
  have t := native_pair.expLog.large x
  obtain ⟨a,p⟩ := native_pair.levels.covers t
  have u := native_pair.levels.large a
  have w : native_pair.expLog.Same (native_pair.lambda a) (native_pair.kappa x) :=
    ⟨reaches t p.2.1,reaches u p.2.2⟩
  exact ⟨a,Signs.Atomic.antisymm (native_pair.levels.representatives.simple a _ p)
    (native_pair.expLog.representatives.simple x _ ⟨u,native_pair.expLog.same_symm w⟩)⟩

theorem lambda_iter (x : Surreal.{u}) (n : ℕ) : T^[n] (native_pair.lambda x) = L^[n] (native_pair.lambda x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := (orbit x n).2
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' L,ih,w,
      double_value,log_double_omega]

theorem kappa_iter (x : Surreal.{u}) (n : ℕ) : T^[n] (native_pair.kappa x) = L^[n] (native_pair.kappa x) := by
  obtain ⟨a,w⟩ := kappa_level x
  rw [← w]
  exact lambda_iter a n

end Dissertation.Phase2.AtomicAdmission
