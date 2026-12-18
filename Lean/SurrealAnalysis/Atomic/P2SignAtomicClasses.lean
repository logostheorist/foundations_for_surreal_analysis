import SurrealAnalysis.Atomic.P2SignAtomicGrowth

/-! Identify the generic families with exp-log classes and levels.
The common iterate may always be chosen using a maximum. -/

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
open Dissertation.B045
open Cuesta (Arch)

def ExpLog (e l : Unary.{u}) (x y : Surreal.{u}) :=
  ∃ n : ℕ, l^[n] y ≤ x ∧ x ≤ e^[n] y

def Level (l : Unary.{u}) (x y : Surreal.{u}) :=
  ∃ n : ℕ, Arch (l^[n] x) (l^[n] y)

def LogAtomic (l : Unary.{u}) (x : Surreal.{u}) :=
  Large x ∧ ∀ n : ℕ, ∃ b, l^[n] x = omegaMap b

namespace Pair
variable (s : Pair e l)
include s

theorem upper_test (p : Large x) (n k : ℕ) :
    x ≤ upper e l n k y ↔ l^[n] x ≤ low (k+1) * l^[n] y := by
  unfold upper
  conv => lhs; lhs; rw [← s.cancel_right p n]
  exact (s.mono.iterate n).le_iff_le

theorem level_reach (p : Large x) (q : Large y) (n : ℕ)
    (w : Dom (l^[n] x) (l^[n] y)) : s.levels.Reaches x y := by
  obtain ⟨k,t⟩ := mul_le_of_dom (s.large_down p n).pos (s.large_down q n).pos w
  exact ⟨(n,k),((s.upper_test p _ _).mpr t).trans (s.upper_succ q _ _)⟩

theorem dom_reach (p : Large x) (q : Large y) (r : s.levels.Reaches x y) :
    ∃ m : ℕ, ∀ n ≥ m, Dom (l^[n] x) (l^[n] y) := by
  obtain ⟨⟨h,k⟩,t⟩ := r
  refine ⟨h+1,fun n hn => dom_of_mul_le (s.large_down p n).pos
    (s.large_down q n).pos (k+1) ((s.upper_test p n k).mp ?_)⟩
  exact (show x ≤ upper e l (h+1) k y from t).trans (s.promote q k hn)

theorem level_iff (p : Large x) (q : Large y) : Level l x y ↔ s.levels.Same x y := by
  constructor
  · rintro ⟨n,t,u⟩
    exact ⟨s.level_reach p q n t,s.level_reach q p n u⟩
  rintro ⟨t,u⟩
  obtain ⟨n,a⟩ := s.dom_reach p q t
  obtain ⟨m,b⟩ := s.dom_reach q p u
  exact ⟨max n m,a _ (le_max_left _ _),b _ (le_max_right _ _)⟩

theorem reaches_raise (w : s.levels.Reaches x y) : s.levels.Reaches (e x) (e y) := by
  obtain ⟨⟨n,k⟩,w⟩ := w
  refine ⟨(n+1,k),?_⟩
  change e x ≤ upper e l (n+1+1) k (e y)
  rw [upper,Function.iterate_succ_apply l,s.log_exp,Function.iterate_succ_apply' e]
  exact s.mono.monotone w

theorem up_before (p : Large x) (q : Large y) (t : x ≤ y) : s.levels.Reaches x y :=
  s.level_reach p q 0 (Dissertation.B047.posDom p.pos.le t)

theorem level_equiv : Equivalence
    (fun x y : {v : Surreal.{u} // Large v} => Level l x.val y.val) := by
  refine ⟨fun a => (s.level_iff a.property a.property).mpr (s.levels.same_refl a.property),
    fun {a b} t => (s.level_iff b.property a.property).mpr
      (s.levels.same_symm ((s.level_iff a.property b.property).mp t)),?_⟩
  intro a b c u v
  exact (s.level_iff a.property c.property).mpr
    (s.levels.same_trans a.property b.property c.property
      ((s.level_iff a.property b.property).mp u) ((s.level_iff b.property c.property).mp v))

end Pair

namespace Inputs
variable (s : Inputs e l)
include s

theorem common_iterate (p : Large x) (q : Large y) (w : s.expLog.Same x y) :
    ∃ n : ℕ, l^[n] y ≤ x ∧ x < e^[n] y := by
  obtain ⟨⟨a,v⟩,⟨b,u⟩⟩ := w
  refine ⟨max a b + 1,?_,(show x ≤ e^[a] y from v).trans_lt
    (s.up_strict q (Nat.lt_succ_of_le (le_max_left _ _)))⟩
  apply (s.mono.iterate _).le_iff_le.mp
  rw [s.cancel_right q]
  exact (show y ≤ e^[b] x from u).trans
    ((s.up_strict p).monotone (le_trans (le_max_right a b) (Nat.le_succ _)))

theorem expLog_iff (p : Large x) (q : Large y) : ExpLog e l x y ↔ s.expLog.Same x y := by
  constructor
  · rintro ⟨n,r,t⟩
    exact ⟨⟨n,t⟩,⟨n,(s.cancel_right q n).symm.trans_le ((s.mono.iterate _).monotone r)⟩⟩
  intro w
  obtain ⟨n,t,v⟩ := s.common_iterate p q w
  exact ⟨n,t,v.le⟩

theorem expLog_equiv : Equivalence
    (fun x y : {v : Surreal.{u} // Large v} => ExpLog e l x.val y.val) := by
  refine ⟨fun a => (s.expLog_iff a.property a.property).mpr (s.expLog.same_refl a.property),
    fun {a b} t => (s.expLog_iff b.property a.property).mpr
      (s.expLog.same_symm ((s.expLog_iff a.property b.property).mp t)),?_⟩
  intro a b c u v
  exact (s.expLog_iff a.property c.property).mpr
    (s.expLog.same_trans a.property b.property c.property
      ((s.expLog_iff a.property b.property).mp u) ((s.expLog_iff b.property c.property).mp v))

theorem reaches_expLog (q : Large y) (t : s.levels.Reaches x y) : x < e y := by
  obtain ⟨i,v⟩ := t
  exact v.trans_lt (s.exp_far q i)

theorem level_refines (p : Large x) (q : Large y) (t : Level l x y) : ExpLog e l x y := by
  have v := (s.level_iff p q).mp t
  exact (s.expLog_iff p q).mpr
    ⟨⟨1,(s.reaches_expLog q v.1).le⟩,⟨1,(s.reaches_expLog p v.2).le⟩⟩

end Inputs
end Dissertation.Phase2.Signs.Atomic
