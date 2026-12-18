import SurrealAnalysis.Atomic.AtomicCuts

/-! The lower bound uses ordinal inputs only. A jump past an omega
power reaches both the next exponent and the omega power of that exponent.
No regularity or uncountable cofinality hypothesis enters. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}

local notation "W" => (omega0 ^ ·)
variable {s : Ordinal.{u} → Ordinal.{u}}

structure Growth (s : Ordinal.{u} → Ordinal.{u}) : Prop where
  mono : StrictMono s
  start : omega0 ≤ s 0
  step : ∀ a r : Ordinal.{u}, 0 < r → omega0 ^ r ≤ s a →
    omega0 ^ Order.succ r ≤ s (Order.succ a) ∧
    omega0 ^ (omega0 ^ r) ≤ s (Order.succ a)

theorem w_normal : IsNormal (W : Ordinal.{u} → Ordinal.{u}) := isNormal_opow one_lt_omega0

theorem Growth.pow (h : Growth s) (a : Ordinal.{u}) : omega0 ^ a ≤ s a := by
  induction a using Ordinal.limitRecOn with
  | H₁ => rw [opow_zero]; exact one_lt_omega0.le.trans h.start
  | H₂ a ih =>
    rcases (Ordinal.zero_le a).eq_or_lt with eq | pos
    · subst a
      rw [← Ordinal.add_one_eq_succ,zero_add,opow_one]
      exact h.start.trans (h.mono.monotone (Ordinal.zero_le _))
    · exact (h.step a a pos ih).1
  | H₃ a ha ih =>
    exact (w_normal.limit_le ha).mpr fun b l => (ih b l).trans (h.mono.monotone l.le)

theorem eps_range {a : Ordinal.{u}} (h : omega0 ^ a = a) : ∃ i, eps i = a := by
  unfold eps
  rw [phi_nonzero one_ne_zero]
  apply (fp_iff_derivBFamily (fun i _ => phi_normal i)).mp
  intro i hi
  rw [lt_one_iff_zero.mp hi,phi_zero]
  exact h

/-- A limit block of indices reaches an epsilon number strictly
above every earlier output. The first missed exponent is itself fixed. -/
theorem Growth.block (h : Growth s) {d : Ordinal.{u}} (hd : IsLimit d) :
    ∃ i, eps i ≤ s d ∧ (∀ b < d, s b < eps i) ∧
      ∀ t, (∀ b < d, s b < t) → eps i ≤ t := by
  let S : Set Ordinal.{u} := {r | ∀ b < d, s b < omega0 ^ r}
  have ne : S.Nonempty := ⟨s d,fun b l => (h.mono l).trans_le w_normal.le_apply⟩
  let r := sInf S
  have top : ∀ b < d, s b < omega0 ^ r := csInf_mem ne
  have dp : 0 < d := lt_of_le_of_ne (Ordinal.zero_le _) hd.1.symm
  have bot : 1 < r := by
    apply w_normal.strictMono.lt_iff_lt.mp
    rw [opow_one]
    exact h.start.trans_lt (top 0 dp)
  have reach (a) (ar : a < r) (ap : 0 < a) :
      Order.succ a < r ∧ omega0 ^ a < r := by
    have bad : a ∉ S := fun ha => ar.not_le (csInf_le' ha)
    change ¬ ∀ b < d, s b < omega0 ^ a at bad
    push_neg at bad
    obtain ⟨b,hb,le⟩ := bad
    have lt := top _ (hd.succ_lt hb)
    have j := h.step b a ap le
    exact ⟨w_normal.strictMono.lt_iff_lt.mp (j.1.trans_lt lt),
           w_normal.strictMono.lt_iff_lt.mp (j.2.trans_lt lt)⟩
  have lim : IsLimit r := by
    refine ⟨(zero_lt_one.trans bot).ne',fun a ha => ?_⟩
    rcases (Ordinal.zero_le a).eq_or_lt with eq | pos
    · rw [← eq,← Ordinal.add_one_eq_succ,zero_add]; exact bot
    · exact (reach a ha pos).1
  have fixed : omega0 ^ r = r := by
    refine le_antisymm ((w_normal.limit_le lim).mpr ?_) w_normal.le_apply
    intro a ha
    rcases (Ordinal.zero_le a).eq_or_lt with eq | pos
    · rw [← eq,opow_zero]; exact bot.le
    · exact (reach a ha pos).2.le
  obtain ⟨i,hi⟩ := eps_range fixed
  refine ⟨i,?_,?_,?_⟩
  · rw [hi]
    exact csInf_le' (s := S) (fun b l => (h.mono l).trans_le w_normal.le_apply)
  · rw [hi]; exact fun b hb => (top b hb).trans_eq fixed
  · intro t ht
    rw [hi]
    exact csInf_le' (s := S) (fun b l => (ht b l).trans_le w_normal.le_apply)

def blockIndex (i : Ordinal.{u}) := omega0 ^ (omega0 ^ i)

theorem block_limit (i : Ordinal.{u}) : IsLimit (blockIndex i) :=
  isLimit_opow_left isLimit_omega0 (opow_pos _ omega0_pos).ne'

theorem block_mono : StrictMono (blockIndex : Ordinal.{u} → Ordinal.{u}) :=
  w_normal.strictMono.comp w_normal.strictMono

theorem Growth.epsilon (h : Growth s) (i : Ordinal.{u}) : eps i ≤ s (blockIndex i) := by
  induction i using Ordinal.induction with
  | h i ih =>
    obtain ⟨j,hj,lt,_⟩ := h.block (block_limit i)
    have e : i ≤ j := le_of_forall_lt fun b hb =>
      (phi_normal 1).strictMono.lt_iff_lt.mp ((ih b hb).trans_lt (lt _ (block_mono hb)))
    exact ((phi_normal 1).monotone e).trans hj

/-- This test works for arbitrary strict heights, including successors. -/
theorem Growth.forces (h : Growth s) {T : Ordinal.{u}} (c : ∀ a < T, s a < T) :
    ∀ i < T, eps i < T := by
  have pw (i) (hi : i < T) := (h.pow i).trans_lt (c i hi)
  exact fun i hi => (h.epsilon i).trans_lt (c _ (pw _ (pw i hi)))

theorem zeta_range {a : Ordinal.{u}} (h : eps a = a) : ∃ i, zeta i = a := by
  unfold zeta
  rw [phi_nonzero (by norm_num : (2 : Ordinal.{u}) ≠ 0)]
  apply (fp_iff_derivBFamily (fun i _ => phi_normal i)).mp
  intro i hi
  have small : i ≤ 1 := Order.lt_succ_iff.mp (by
    rw [← Ordinal.add_one_eq_succ,show (1 : Ordinal.{u})+1 = 2 by norm_num]; exact hi)
  rcases small.eq_or_lt with rfl|lt
  · exact h
  · rw [lt_one_iff_zero.mp lt,phi_zero]
    exact (congrArg (W : Ordinal.{u} → Ordinal.{u}) h.symm).trans ((eps_omega_fixed a).trans h)

/-- The first positive closed height is the first fixed point,
even though a closed height need not be a limit. -/
theorem least_zeta {T : Ordinal.{u}} (pos : 0 < T) (c : ∀ a < T, eps a < T) :
    zeta 0 ≤ T := by
  have n : nfp eps 0 ≤ T := by
    apply nfp_le
    intro k
    suffices eps^[k] 0 < T from this.le
    induction k with
    | zero => exact pos
    | succ k ih => rw [Function.iterate_succ_apply']; exact c _ ih
  obtain ⟨i,hi⟩ := zeta_range ((phi_normal 1).nfp_fp (0 : Ordinal.{u}))
  exact ((phi_normal 2).monotone (Ordinal.zero_le i)).trans (hi.trans_le n)
end Dissertation.LogAtomic
