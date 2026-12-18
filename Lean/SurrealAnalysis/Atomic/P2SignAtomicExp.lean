import SurrealAnalysis.Atomic.P2SignAtomicRep
import SurrealAnalysis.Atomic.NegativeKappa

/-! Explicit exponential inputs. The field closure, scale inequalities
and exceptional epsilon case of B079 are consequences here. -/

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

structure Pair (e l : Unary.{u}) : Prop where
  inverse : InverseOn positives e l
  mono : StrictMono e
  add : ∀ x y, e (x+y) = e x * e y
  finite : ∀ n : ℕ, ∃ m, e^[n] 0 ≤ low m
  cofinal : ∀ m, ∃ n : ℕ, low m ≤ e^[n] 0

structure Inputs (e l : Unary.{u}) extends Pair e l : Prop where
  exp_closed : ∀ d, Preserves e (eps d)
  log_closed : ∀ d y, 0 < y → length y < eps d → length (l y) < eps d
  scale : Dissertation.ExpDiagram.Relation e Growth.g

theorem Inputs.analytic (s : Inputs e l) : Analytic e l :=
  ⟨s.exp_closed,s.log_closed,fun i => Facts.fieldBounds (eps_omega_fixed i)⟩

def onOrd (a : Ordinal.{u}) := length (Growth.g (ι a))

theorem Inputs.expScale (s : Inputs e l) : ExpScale e onOrd := by
  refine ⟨s.mono,?_,?_,?_⟩
  · intro a p
    rw [← Dissertation.GroundDiagram.ordinal_power,
      s.scale _ (Growth.positive_emb p),Growth.g_ordinal_value p,
      Dissertation.GroundDiagram.ordinal_power,Dissertation.GroundDiagram.ordinal_power]
    rfl
  · intro a p
    have t : 1 ≤ ι a := by
      rw [← emb_unit]
      exact toSurreal.monotone (one_le_iff_pos.mpr p)
    exact toSurreal.le_iff_le.mp ((Growth.g_lower t).trans (le_length _))
  intro a p w
  obtain ⟨d,t⟩ := (Growth.eps_iff a).mp w
  have v := (Growth.ordinal_result p).1
    (Growth.window_iff.mpr ⟨d,0,by simp [t]⟩)
  rw [onOrd,v,← emb_succ,length_ordinal]

theorem low_nat (n : ℕ) : low.{u} n = n := Facts.nat_emb _

namespace Pair
variable (s : Pair e l)
include s

theorem exp_pos (x : Surreal.{u}) : 0 < e x := s.inverse.into x

theorem exp_log (p : 0 < x) : e (l x) = x := s.inverse.right _ p

theorem log_exp (x : Surreal.{u}) : l (e x) = x := s.inverse.left _

theorem large_exp (p : Large x) : Large (e x) := by
  intro m
  obtain ⟨n,u⟩ := s.cofinal m
  cases n with
  | zero => exact u.trans_lt (s.exp_pos _)
  | succ n =>
    obtain ⟨k,t⟩ := s.finite n
    rw [Function.iterate_succ_apply'] at u
    exact u.trans_lt (s.mono (t.trans_lt (p k)))

theorem large_log (p : Large x) : Large (l x) := by
  intro m
  obtain ⟨n,u⟩ := s.cofinal m
  obtain ⟨k,t⟩ := s.finite (n+1)
  rw [Function.iterate_succ_apply'] at t
  apply s.mono.lt_iff_lt.mp
  rw [s.exp_log p.pos]
  exact ((s.mono.monotone u).trans t).trans_lt (p k)

theorem large_up (p : Large x) (n : ℕ) : Large (e^[n] x) := by
  induction n with
  | zero => exact p
  | succ n ih => rw [Function.iterate_succ_apply']; exact s.large_exp ih

theorem large_down (p : Large x) (n : ℕ) : Large (l^[n] x) := by
  induction n with
  | zero => exact p
  | succ n ih => rw [Function.iterate_succ_apply']; exact s.large_log ih

theorem cancel_left (x : Surreal.{u}) (n : ℕ) : l^[n] (e^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply l,Function.iterate_succ_apply' e,s.log_exp,ih]

theorem cancel_right (p : Large y) (n : ℕ) : e^[n] (l^[n] y) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply e,Function.iterate_succ_apply' l,
      s.exp_log (s.large_down p n).pos,ih]

theorem adj (p : Large y) (n : ℕ) : e^[n] x < y ↔ x < l^[n] y := by
  conv => lhs; rhs; rw [← s.cancel_right p n]
  exact (s.mono.iterate n).lt_iff_lt

theorem down_mono (p : Large x) (q : Large y) (t : x ≤ y) (n : ℕ) :
    l^[n] x ≤ l^[n] y := by
  apply (s.mono.iterate n).le_iff_le.mp
  rwa [s.cancel_right p,s.cancel_right q]

theorem exp_int (x : Surreal.{u}) (k : ℕ) : e (low k * x) = (e x)^k := by
  rw [low_nat]
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    have t := s.add 0 0
    rw [add_zero] at t
    exact (mul_left_cancel₀ (s.exp_pos 0).ne' (t.symm.trans (mul_one _).symm))
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,s.add,ih,pow_succ]

end Pair
end Dissertation.Phase2.Signs.Atomic
