import SurrealAnalysis.Atomic.P2SignAtomicFibres

/-! The half-index lambda number lies strictly between omega and
its exponential. No finite word applied to any kappa number reaches it. -/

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

inductive Reach (e l : Unary.{u}) (x : Surreal.{u}) : Surreal.{u} → Prop
  | start : Reach e l x x
  | exp {y} : Reach e l x y → Reach e l x (e y)
  | log {y} : Reach e l x y → Reach e l x (l y)

namespace Pair
variable (s : Pair e l)
include s

theorem normalize (p : Large x) (r : Reach e l x y) :
    (∃ n : ℕ, y = e^[n] x) ∨ (∃ n : ℕ, y = l^[n] x) := by
  induction r with
  | start => exact .inl ⟨0,rfl⟩
  | exp _ ih =>
    rcases ih with ⟨n,rfl⟩|⟨_|n,rfl⟩
    · exact .inl ⟨n+1,(Function.iterate_succ_apply' e n x).symm⟩
    · exact .inl ⟨1,rfl⟩
    exact .inr ⟨n,by rw [Function.iterate_succ_apply',s.exp_log (s.large_down p n).pos]⟩
  | log _ ih =>
    rcases ih with ⟨_|n,rfl⟩|⟨n,rfl⟩
    · exact .inr ⟨1,rfl⟩
    · exact .inl ⟨n,by rw [Function.iterate_succ_apply',s.log_exp]⟩
    exact .inr ⟨n+1,(Function.iterate_succ_apply' l n x).symm⟩

end Pair

namespace Inputs
variable (s : Inputs e l)
include s

theorem same_reach (p : Large x) (r : Reach e l x y) : s.expLog.Same x y := by
  rcases s.normalize p r with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact ⟨⟨0,(s.up_strict p).monotone (Nat.zero_le n)⟩,⟨n,le_rfl⟩⟩
  have t := (s.up_strict (s.large_down p n)).monotone (Nat.zero_le n)
  change l^[n] x ≤ e^[n] (l^[n] x) at t
  exact ⟨⟨n,(s.cancel_right p _).ge⟩,⟨0,t.trans_eq (s.cancel_right p _)⟩⟩

theorem no_middle (p : Large x) (lower : x < y) (upper : y < e x) : ¬ Reach e l x y := by
  intro r
  rcases s.normalize p r with ⟨_|n,rfl⟩|⟨n,rfl⟩
  · exact lt_irrefl _ lower
  · exact upper.not_le ((s.up_strict p).monotone (Nat.succ_le_succ (Nat.zero_le n)))
  have t := (s.up_strict (s.large_down p n)).monotone (Nat.zero_le n)
  exact lower.not_le (t.trans_eq (s.cancel_right p _))

theorem half_index :
    LogAtomic l (s.lambda (1/2)) ∧ ∀ x, ¬ Reach e l (s.kappa x) (s.lambda (1/2)) := by
  refine ⟨s.lambda_atomic _,?_⟩
  have pl := s.expLog.large 0
  have lo : s.kappa 0 < s.lambda (1/2) := by
    rw [s.k_zero,← s.l_zero]
    exact s.levels.strict (by norm_num)
  have hi : s.lambda (1/2) < e (s.kappa 0) := by
    rw [s.k_zero,← s.l_zero]
    have u := s.lambda_succ 0
    rw [emb_succ,Dissertation.B049.emb_zero,zero_add] at u
    rw [← u]
    exact s.levels.strict (by norm_num)
  have t : s.lambda (1/2) ∈ s.expLog.fibre 0 :=
    ⟨s.levels.large _,⟨0,lo.le⟩,⟨1,hi.le⟩⟩
  intro x r
  have a : s.lambda (1/2) ∈ s.expLog.fibre x :=
    ⟨s.levels.large _,s.same_reach (s.expLog.large _) r⟩
  have w := s.expLog.unique a t
  exact s.no_middle pl lo hi (w ▸ r)

theorem finite_compositions (d : Ordinal.{u}) (w : List Unary.{u})
    (p : ∀ f ∈ w, f = s.kappa ∨ f = s.lambda) :
    Preserves (w.foldr Function.comp id) (zeta d) :=
  atomic_word s.kappa_bounds.upper s.lambda_bounds.upper d w p

theorem both_closed (d : Ordinal.{u}) :
    Preserves s.kappa (zeta d) ∧ Preserves s.lambda (zeta d) :=
  ⟨zeta_closed s.kappa_bounds.upper _,zeta_closed s.lambda_bounds.upper _⟩

end Inputs
end Dissertation.Phase2.Signs.Atomic
