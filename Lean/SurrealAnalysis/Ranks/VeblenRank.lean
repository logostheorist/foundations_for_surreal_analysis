import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Game.Birthday
import Mathlib.SetTheory.Surreal.Basic
import Mathlib.Tactic.NormNum

/-!
# B060: the step-function counterexample to the composition maximum rule

All ordinal functions below are constructed, not postulated. `phi` is the
Veblen hierarchy based on ordinal exponentiation with base omega. The domain
of the step functions is Mathlib's actual quotient type of surreal numbers.

Length is defined by the Conway construction: the least birthday of a
numeric pre-game representing the surreal value. No sign-sequence
presentation or NBG Class object is constructed. The README records this
convention and the formalization's scope.
-/

noncomputable section

universe u

namespace Dissertation.B060

open Ordinal SetTheory

/-- The Veblen hierarchy, using the common-fixed-point enumerator at every
nonzero index. Arithmetic in the hierarchy indices is ordinal arithmetic. -/
def phi (a : Ordinal.{u}) : Ordinal.{u} → Ordinal.{u} :=
  if a = 0 then (omega0 ^ ·)
  else derivBFamily a (fun b _ => phi b)
termination_by a
decreasing_by assumption

@[simp] theorem phi_zero : phi (0 : Ordinal.{u}) = (omega0 ^ ·) := by
  rw [phi]
  simp

theorem phi_nonzero {a : Ordinal.{u}} (ha : a ≠ 0) :
    phi a = derivBFamily a (fun b _ => phi b) := by
  rw [phi]
  simp [ha]

theorem phi_normal (a : Ordinal.{u}) : IsNormal (phi a) := by
  by_cases ha : a = 0
  · subst a
    exact phi_zero ▸ isNormal_opow one_lt_omega0
  · rw [phi_nonzero ha]
    exact isNormal_derivBFamily _

theorem phi_fixed {a b : Ordinal.{u}} (h : b < a) (x : Ordinal.{u}) :
    phi b (phi a x) = phi a x := by
  have ha : a ≠ 0 := ne_of_gt ((Ordinal.zero_le b).trans_lt h)
  rw [phi_nonzero ha]
  exact derivBFamily_fp (i := b) (hi := h) (phi_normal b) x

/-- The nonzero hierarchy levels really enumerate all common fixed points
of the preceding levels, in increasing order. -/
theorem phi_eq_enumeration {a : Ordinal.{u}} (ha : a ≠ 0) :
    phi a = enumOrd (⋂ (b) (_ : b < a), Function.fixedPoints (phi b)) := by
  rw [phi_nonzero ha]
  exact derivBFamily_eq_enumOrd (fun b _ => phi_normal b)

theorem phi_pos {a : Ordinal.{u}} (ha : 0 < a) (x : Ordinal.{u}) :
    0 < phi a x := by
  have h := phi_fixed ha x
  rw [phi_zero] at h
  rw [← h]
  exact opow_pos _ omega0_pos

theorem one_lt_phi {a : Ordinal.{u}} (ha : 0 < a) (x : Ordinal.{u}) :
    1 < phi a x := by
  have h := (isNormal_opow one_lt_omega0).strictMono (phi_pos ha x)
  have hf : omega0 ^ phi a x = phi a x := by
    simpa only [phi_zero] using phi_fixed ha x
  simpa only [opow_zero, hf] using h

abbrev eps : Ordinal.{u} → Ordinal.{u} := phi 1
abbrev zeta : Ordinal.{u} → Ordinal.{u} := phi 2
abbrev eta : Ordinal.{u} → Ordinal.{u} := phi 3

def H : Ordinal.{u} := zeta 0
def K : Ordinal.{u} := zeta H

theorem eps_H : eps H = H := by
  exact phi_fixed (by norm_num : (1 : Ordinal) < 2) 0

theorem eps_K : eps K = K := by
  exact phi_fixed (by norm_num : (1 : Ordinal) < 2) H

theorem one_lt_H : (1 : Ordinal.{u}) < H := one_lt_phi (by norm_num) 0

theorem H_lt_K : (H : Ordinal.{u}) < K :=
  (phi_normal 2).strictMono (zero_lt_one.trans one_lt_H)

theorem zeta_one_lt_K : zeta (1 : Ordinal.{u}) < K :=
  (phi_normal 2).strictMono one_lt_H

theorem eps_one_lt_H : eps (1 : Ordinal.{u}) < H := by
  simpa only [eps_H] using (phi_normal 1).strictMono one_lt_H

theorem K_lt_eta_zero : (K : Ordinal.{u}) < eta 0 := by
  have hL : (0 : Ordinal.{u}) < eta 0 := phi_pos (by norm_num) 0
  have hf : zeta (eta (0 : Ordinal.{u})) = eta 0 :=
    phi_fixed (a := 3) (b := 2) (by exact_mod_cast (by decide : (2 : ℕ) < 3)) 0
  have hH : (H : Ordinal.{u}) < eta 0 := by
    have h := (phi_normal 2).strictMono hL
    simpa only [hf] using h
  have h := (phi_normal 2).strictMono hH
  simpa only [hf] using h

/-- The construction stages at which a numeric form represents `x`. -/
def numericBirthdays (x : Surreal.{u}) : Set Ordinal.{u} :=
  {a | ∃ y : {g : PGame.{u} // g.Numeric}, (⟦y⟧ : Surreal) = x ∧ y.val.birthday = a}

theorem numericBirthdays_nonempty (x : Surreal.{u}) : (numericBirthdays x).Nonempty := by
  exact ⟨(Quotient.out x).val.birthday, Quotient.out x, Quotient.out_eq x, rfl⟩

/-- Conway length: the first construction stage at which a numeric form
represents the surreal value. Non-numeric game forms are excluded. -/
def length (x : Surreal.{u}) : Ordinal.{u} := sInf (numericBirthdays x)

theorem length_eq_numericBirthday (x : Surreal.{u}) :
    ∃ y : {g : PGame.{u} // g.Numeric}, (⟦y⟧ : Surreal) = x ∧ y.val.birthday = length x :=
  csInf_mem (numericBirthdays_nonempty x)

@[simp] theorem length_zero : length (0 : Surreal.{u}) = 0 := by
  apply le_antisymm _ (Ordinal.zero_le _)
  exact csInf_le' ⟨⟨0, PGame.numeric_zero⟩, rfl, PGame.birthday_zero⟩

theorem toGame_le_iff (x y : Surreal.{u}) : Surreal.toGame x ≤ Surreal.toGame y ↔ x ≤ y := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  rfl

theorem le_length (x : Surreal.{u}) : x ≤ Ordinal.toSurreal (length x) := by
  obtain ⟨y, hy, hb⟩ := length_eq_numericBirthday x
  rw [← hb, ← hy]
  exact PGame.le_birthday y.val

@[simp] theorem length_ordinal (a : Ordinal.{u}) : length (Ordinal.toSurreal a) = a := by
  apply le_antisymm
  · exact csInf_le' ⟨⟨a.toPGame, PGame.numeric_toPGame a⟩, rfl,
      PGame.birthday_ordinalToPGame a⟩
  · exact Ordinal.toSurreal.le_iff_le.mp (le_length (Ordinal.toSurreal a))

theorem lt_ordinal_of_length_lt {x : Surreal.{u}} {a : Ordinal.{u}}
    (h : length x < a) : x < Ordinal.toSurreal a :=
  (le_length x).trans_lt (Ordinal.toSurreal.strictMono h)

/-- The leading Cantor monomial of an ordinal length, with zero treated
separately. In particular its value at an epsilon number is that number. -/
def leading (a : Ordinal.{u}) : Ordinal.{u} :=
  if a = 0 then 0 else omega0 ^ log omega0 a

def rho (x : Surreal.{u}) : Ordinal.{u} := leading (length x)

@[simp] theorem rho_zero : rho (0 : Surreal.{u}) = 0 := by
  simp [rho, leading]

theorem leading_fixed {a : Ordinal.{u}} (ha : omega0 ^ a = a) : leading a = a := by
  have hp : 0 < a := by rw [← ha]; exact opow_pos _ omega0_pos
  rw [leading, if_neg (ne_of_gt hp), ← ha, log_opow one_lt_omega0]

theorem rho_H : rho (Ordinal.toSurreal H : Surreal.{u}) = H := by
  rw [rho, length_ordinal]
  apply leading_fixed
  simpa only [phi_zero] using phi_fixed (a := 2) (b := 0) (by norm_num) (0 : Ordinal.{u})

theorem rho_K : rho (Ordinal.toSurreal K : Surreal.{u}) = K := by
  rw [rho, length_ordinal]
  apply leading_fixed
  simpa only [phi_zero] using phi_fixed (a := 2) (b := 0) (by norm_num) (H : Ordinal.{u})

theorem K_limit : IsLimit (K : Ordinal.{u}) := by
  have hf : omega0 ^ (K : Ordinal.{u}) = K := by
    simpa only [phi_zero] using phi_fixed (a := 2) (b := 0) (by norm_num) (H : Ordinal.{u})
  rw [← hf]
  exact isLimit_opow_left isLimit_omega0 (ne_of_gt (phi_pos (by norm_num) H))

theorem succ_H_lt_K : (H : Ordinal.{u}) + 1 < K := by
  exact K_limit.succ_lt H_lt_K

theorem eps_succ_H_lt_K : eps ((H : Ordinal.{u}) + 1) < K := by
  simpa only [eps_K] using (phi_normal 1).strictMono succ_H_lt_K

theorem H_lt_eps_succ_H : (H : Ordinal.{u}) < eps (H + 1) := by
  have h := (phi_normal 1).strictMono (Order.lt_succ (H : Ordinal.{u}))
  simpa only [eps_H] using h

/-- First step: a jump at epsilon zero, with height H. -/
def p (x : Surreal.{u}) : Surreal.{u} :=
  if Ordinal.toSurreal (eps 0) ≤ x then Ordinal.toSurreal H else 0

/-- Second step: a jump at H, with height K. -/
def q (x : Surreal.{u}) : Surreal.{u} :=
  if Ordinal.toSurreal H ≤ x then Ordinal.toSurreal K else 0

theorem p_below {x : Surreal.{u}} (hx : x < Ordinal.toSurreal (eps 0)) : p x = 0 := by
  exact if_neg (not_le.mpr hx)

theorem q_below {x : Surreal.{u}} (hx : x < Ordinal.toSurreal H) : q x = 0 := by
  exact if_neg (not_le.mpr hx)

@[simp] theorem p_at_eps_zero : p (Ordinal.toSurreal (eps (0 : Ordinal.{u}))) =
    Ordinal.toSurreal H := if_pos le_rfl

@[simp] theorem q_at_H : q (Ordinal.toSurreal (H : Ordinal.{u})) =
    Ordinal.toSurreal K := if_pos le_rfl

@[simp] theorem q_at_zero : q (0 : Surreal.{u}) = 0 := by
  apply q_below
  apply lt_ordinal_of_length_lt
  rw [length_zero]
  exact zero_lt_one.trans one_lt_H

theorem composite_eq (x : Surreal.{u}) :
    (q ∘ p) x = if Ordinal.toSurreal (eps 0) ≤ x then Ordinal.toSurreal K else 0 := by
  by_cases hx : Ordinal.toSurreal (eps 0) ≤ x
  · simp only [Function.comp_apply, p, if_pos hx, q_at_H]
  · simp only [Function.comp_apply, p, if_neg hx, q_at_zero]

/-- The exact output cutoff used by the dissertation's partial-rank test. -/
def PartialBound (f : Surreal.{u} → Surreal.{u}) (gamma a : Ordinal.{u}) : Prop :=
  ∀ x, length x < eps gamma → rho (f x) < phi (a + 1) gamma

/-- A global rank upper bound requires the partial bound at every parameter. -/
def Bound (f : Surreal.{u} → Surreal.{u}) (a : Ordinal.{u}) : Prop :=
  ∀ gamma, PartialBound f gamma a

theorem partial_zero_iff (f : Surreal.{u} → Surreal.{u}) (gamma : Ordinal.{u}) :
    PartialBound f gamma 0 ↔ ∀ x, length x < eps gamma → rho (f x) < eps gamma := by
  simp only [PartialBound, zero_add]

theorem partial_one_iff (f : Surreal.{u} → Surreal.{u}) (gamma : Ordinal.{u}) :
    PartialBound f gamma 1 ↔ ∀ x, length x < eps gamma → rho (f x) < zeta gamma := by
  norm_num [PartialBound]

theorem partial_two_iff (f : Surreal.{u} → Surreal.{u}) (gamma : Ordinal.{u}) :
    PartialBound f gamma 2 ↔ ∀ x, length x < eps gamma → rho (f x) < eta gamma := by
  norm_num [PartialBound]

theorem p_bound_one : Bound (p : Surreal.{u} → Surreal.{u}) 1 := by
  intro gamma
  apply (partial_one_iff _ _).mpr
  intro x hx
  by_cases hg : gamma = 0
  · subst gamma
    rw [p_below (lt_ordinal_of_length_lt hx), rho_zero]
    exact phi_pos (by norm_num) 0
  · by_cases hp : Ordinal.toSurreal (eps 0) ≤ x
    · rw [p, if_pos hp, rho_H]
      exact (phi_normal 2).strictMono (Ordinal.pos_iff_ne_zero.mpr hg)
    · rw [p, if_neg hp, rho_zero]
      exact phi_pos (by norm_num) gamma

theorem q_bound_one : Bound (q : Surreal.{u} → Surreal.{u}) 1 := by
  intro gamma
  apply (partial_one_iff _ _).mpr
  intro x hx
  by_cases hg : gamma ≤ H
  · have hlen : length x < H := hx.trans_le (by
      simpa only [eps_H] using (phi_normal 1).monotone hg)
    rw [q_below (lt_ordinal_of_length_lt hlen), rho_zero]
    exact phi_pos (by norm_num) gamma
  · by_cases hq : Ordinal.toSurreal H ≤ x
    · rw [q, if_pos hq, rho_K]
      exact (phi_normal 2).strictMono (lt_of_not_ge hg)
    · rw [q, if_neg hq, rho_zero]
      exact phi_pos (by norm_num) gamma

theorem composite_bound_two : Bound (q ∘ p : Surreal.{u} → Surreal.{u}) 2 := by
  intro gamma
  apply (partial_two_iff _ _).mpr
  intro x _hx
  rw [composite_eq]
  split_ifs
  · rw [rho_K]
    exact K_lt_eta_zero.trans_le ((phi_normal 3).monotone (Ordinal.zero_le gamma))
  · rw [rho_zero]
    exact phi_pos (by norm_num) gamma

theorem eps_zero_lt_eps_one : eps (0 : Ordinal.{u}) < eps 1 :=
  (phi_normal 1).strictMono zero_lt_one

theorem p_not_partial_zero_at_one : ¬ PartialBound (p : Surreal.{u} → Surreal.{u}) 1 0 := by
  intro h
  have hbad := (partial_zero_iff _ _).mp h (Ordinal.toSurreal (eps 0)) (by
    rw [length_ordinal]
    exact eps_zero_lt_eps_one)
  rw [p_at_eps_zero, rho_H] at hbad
  exact (not_lt_of_gt eps_one_lt_H) hbad

theorem q_not_partial_zero_at_succ_H :
    ¬ PartialBound (q : Surreal.{u} → Surreal.{u}) (H + 1) 0 := by
  intro h
  have hbad := (partial_zero_iff _ _).mp h (Ordinal.toSurreal H) (by
    rw [length_ordinal]
    exact H_lt_eps_succ_H)
  rw [q_at_H, rho_K] at hbad
  exact (not_lt_of_gt eps_succ_H_lt_K) hbad

theorem composite_not_partial_one_at_one :
    ¬ PartialBound (q ∘ p : Surreal.{u} → Surreal.{u}) 1 1 := by
  intro h
  have hbad := (partial_one_iff _ _).mp h (Ordinal.toSurreal (eps 0)) (by
    rw [length_ordinal]
    exact eps_zero_lt_eps_one)
  simp only [Function.comp_apply, p_at_eps_zero, q_at_H, rho_K] at hbad
  exact (not_lt_of_gt zeta_one_lt_K) hbad

/-- Rank is the least successful ordinal cutoff, with top for no successful
cutoff. Thus an empty set of bounds is never silently assigned rank zero. -/
def rankOfBounds (B : Ordinal.{u} → Prop) : WithTop Ordinal.{u} := by
  classical
  exact if ∃ a, B a then ↑(sInf {a | B a}) else ⊤

def PVR (f : Surreal.{u} → Surreal.{u}) (gamma : Ordinal.{u}) : WithTop Ordinal.{u} :=
  rankOfBounds (PartialBound f gamma)

/-- Global rank is exactly the supremum of the partial ranks, as in the
manuscript; top represents a proper-Class/unbounded ordinal rank. -/
def VR (f : Surreal.{u} → Surreal.{u}) : WithTop Ordinal.{u} :=
  ⨆ gamma, PVR f gamma

theorem rank_eq_of_least {B : Ordinal.{u} → Prop} {a : Ordinal.{u}}
    (h : IsLeast {b | B b} a) : rankOfBounds B = ↑a := by
  classical
  have hn : ∃ b, B b := ⟨a, h.1⟩
  simp only [rankOfBounds, if_pos hn, h.csInf_eq]

theorem least_zero {B : Ordinal.{u} → Prop} (h : B 0) : IsLeast {b | B b} 0 :=
  ⟨h, fun b _ => Ordinal.zero_le b⟩

theorem least_one {B : Ordinal.{u} → Prop} (h : B 1) (h0 : ¬ B 0) :
    IsLeast {b | B b} 1 := by
  refine ⟨h, ?_⟩
  intro b hb
  by_contra hn
  have hz : b = 0 := Ordinal.lt_one_iff_zero.mp (lt_of_not_ge hn)
  exact h0 (hz ▸ hb)

theorem least_two {B : Ordinal.{u} → Prop} (h : B 2) (h0 : ¬ B 0) (h1 : ¬ B 1) :
    IsLeast {b | B b} 2 := by
  refine ⟨h, ?_⟩
  intro b hb
  by_contra hn
  have hb2 : b < 2 := lt_of_not_ge hn
  have hb1 : b ≤ 1 := by
    rwa [← Ordinal.succ_one, Order.lt_succ_iff] at hb2
  rcases lt_or_eq_of_le hb1 with hz | ho
  · exact h0 ((Ordinal.lt_one_iff_zero.mp hz) ▸ hb)
  · exact h1 (ho ▸ hb)

theorem partial_le_of_bound {f : Surreal.{u} → Surreal.{u}} {gamma a : Ordinal.{u}}
    (h : PartialBound f gamma a) : PVR f gamma ≤ ↑a := by
  classical
  have hn : ∃ b, PartialBound f gamma b := ⟨a, h⟩
  simp only [PVR, rankOfBounds, if_pos hn, WithTop.coe_le_coe]
  exact csInf_le' h

theorem vr_le_of_bound {f : Surreal.{u} → Surreal.{u}} {a : Ordinal.{u}}
    (h : Bound f a) : VR f ≤ ↑a :=
  iSup_le (fun gamma => partial_le_of_bound (h gamma))

theorem vr_eq_of_bound_and_witness {f : Surreal.{u} → Surreal.{u}} {a gamma : Ordinal.{u}}
    (h : Bound f a) (hw : PVR f gamma = ↑a) : VR f = ↑a := by
  apply le_antisymm (vr_le_of_bound h)
  rw [← hw]
  exact le_iSup (fun delta => PVR f delta) gamma

theorem composite_not_partial_zero_at_one :
    ¬ PartialBound (q ∘ p : Surreal.{u} → Surreal.{u}) 1 0 := by
  intro h
  have hbad := (partial_zero_iff _ _).mp h (Ordinal.toSurreal (eps 0)) (by
    rw [length_ordinal]
    exact eps_zero_lt_eps_one)
  simp only [Function.comp_apply, p_at_eps_zero, q_at_H, rho_K] at hbad
  exact (not_lt_of_gt (eps_one_lt_H.trans H_lt_K)) hbad

theorem pvr_p_one : PVR (p : Surreal.{u} → Surreal.{u}) 1 = 1 := by
  exact rank_eq_of_least (least_one (p_bound_one 1) p_not_partial_zero_at_one)

theorem pvr_q_succ_H : PVR (q : Surreal.{u} → Surreal.{u}) (H + 1) = 1 := by
  exact rank_eq_of_least (least_one (q_bound_one (H + 1)) q_not_partial_zero_at_succ_H)

theorem pvr_composite_one : PVR (q ∘ p : Surreal.{u} → Surreal.{u}) 1 = 2 := by
  exact rank_eq_of_least (least_two (composite_bound_two 1)
    composite_not_partial_zero_at_one composite_not_partial_one_at_one)

theorem vr_p : VR (p : Surreal.{u} → Surreal.{u}) = 1 :=
  vr_eq_of_bound_and_witness p_bound_one pvr_p_one

theorem vr_q : VR (q : Surreal.{u} → Surreal.{u}) = 1 :=
  vr_eq_of_bound_and_witness q_bound_one pvr_q_succ_H

theorem vr_composite : VR (q ∘ p : Surreal.{u} → Surreal.{u}) = 2 :=
  vr_eq_of_bound_and_witness composite_bound_two pvr_composite_one

theorem partial_zero_of_vanishes (f : Surreal.{u} → Surreal.{u}) (gamma : Ordinal.{u})
    (hz : ∀ x, length x < eps gamma → f x = 0) : PartialBound f gamma 0 := by
  apply (partial_zero_iff _ _).mpr
  intro x hx
  rw [hz x hx, rho_zero]
  exact phi_pos zero_lt_one gamma

theorem p_partial_zero_at_zero : PartialBound (p : Surreal.{u} → Surreal.{u}) 0 0 := by
  apply partial_zero_of_vanishes
  intro x hx
  exact p_below (lt_ordinal_of_length_lt hx)

theorem q_partial_zero_at_one : PartialBound (q : Surreal.{u} → Surreal.{u}) 1 0 := by
  apply partial_zero_of_vanishes
  intro x hx
  exact q_below (lt_ordinal_of_length_lt (hx.trans eps_one_lt_H))

theorem composite_partial_zero_at_zero :
    PartialBound (q ∘ p : Surreal.{u} → Surreal.{u}) 0 0 := by
  apply partial_zero_of_vanishes
  intro x hx
  simp only [Function.comp_apply, p_below (lt_ordinal_of_length_lt hx), q_at_zero]

theorem pvr_p_zero : PVR (p : Surreal.{u} → Surreal.{u}) 0 = 0 :=
  rank_eq_of_least (least_zero p_partial_zero_at_zero)

theorem pvr_q_one : PVR (q : Surreal.{u} → Surreal.{u}) 1 = 0 :=
  rank_eq_of_least (least_zero q_partial_zero_at_one)

/-- Explicitly verifies the correction to the earlier audit: the composite
has partial rank zero, rather than two, at gamma zero. -/
theorem pvr_composite_zero : PVR (q ∘ p : Surreal.{u} → Surreal.{u}) 0 = 0 :=
  rank_eq_of_least (least_zero composite_partial_zero_at_zero)

theorem q_partial_zero_at_zero : PartialBound (q : Surreal.{u} → Surreal.{u}) 0 0 := by
  apply partial_zero_of_vanishes
  intro x hx
  exact q_below (lt_ordinal_of_length_lt
    (hx.trans (eps_zero_lt_eps_one.trans eps_one_lt_H)))

theorem pvr_q_zero : PVR (q : Surreal.{u} → Surreal.{u}) 0 = 0 :=
  rank_eq_of_least (least_zero q_partial_zero_at_zero)

theorem p_partial_zero_at_succ_H :
    PartialBound (p : Surreal.{u} → Surreal.{u}) (H + 1) 0 := by
  apply (partial_zero_iff _ _).mpr
  intro x _hx
  by_cases hp : Ordinal.toSurreal (eps 0) ≤ x
  · rw [p, if_pos hp, rho_H]
    exact H_lt_eps_succ_H
  · rw [p, if_neg hp, rho_zero]
    exact phi_pos zero_lt_one _

theorem pvr_p_succ_H : PVR (p : Surreal.{u} → Surreal.{u}) (H + 1) = 0 :=
  rank_eq_of_least (least_zero p_partial_zero_at_succ_H)

theorem composite_partial_one_at_succ_H :
    PartialBound (q ∘ p : Surreal.{u} → Surreal.{u}) (H + 1) 1 := by
  apply (partial_one_iff _ _).mpr
  intro x _hx
  rw [composite_eq]
  split_ifs
  · rw [rho_K]
    exact (phi_normal 2).strictMono (Order.lt_succ H)
  · rw [rho_zero]
    exact phi_pos (by norm_num) _

theorem composite_not_partial_zero_at_succ_H :
    ¬ PartialBound (q ∘ p : Surreal.{u} → Surreal.{u}) (H + 1) 0 := by
  intro h
  have hbad := (partial_zero_iff _ _).mp h (Ordinal.toSurreal (eps 0)) (by
    rw [length_ordinal]
    exact eps_zero_lt_eps_one.trans (eps_one_lt_H.trans H_lt_eps_succ_H))
  simp only [Function.comp_apply, p_at_eps_zero, q_at_H, rho_K] at hbad
  exact (not_lt_of_gt eps_succ_H_lt_K) hbad

theorem pvr_composite_succ_H :
    PVR (q ∘ p : Surreal.{u} → Surreal.{u}) (H + 1) = 1 :=
  rank_eq_of_least (least_one composite_partial_one_at_succ_H
    composite_not_partial_zero_at_succ_H)

/-- The three global ranks in the counterexample. -/
theorem step_function_ranks :
    VR p.{u} = 1 ∧ VR q.{u} = 1 ∧ VR (q.{u} ∘ p.{u}) = 2 :=
  ⟨vr_p, vr_q, vr_composite⟩

/-- Every entry of the partial-rank table displayed in the review. -/
theorem partial_rank_table :
    (PVR p.{u} 0 = 0 ∧ PVR q.{u} 0 = 0 ∧ PVR (q.{u} ∘ p.{u}) 0 = 0) ∧
    (PVR p.{u} 1 = 1 ∧ PVR q.{u} 1 = 0 ∧ PVR (q.{u} ∘ p.{u}) 1 = 2) ∧
    (PVR p.{u} (H + 1) = 0 ∧ PVR q.{u} (H + 1) = 1 ∧
      PVR (q.{u} ∘ p.{u}) (H + 1) = 1) :=
  ⟨⟨pvr_p_zero, pvr_q_zero, pvr_composite_zero⟩,
    ⟨pvr_p_one, pvr_q_one, pvr_composite_one⟩,
    ⟨pvr_p_succ_H, pvr_q_succ_H, pvr_composite_succ_H⟩⟩

theorem maximum_rule_fails :
    ¬ VR (q ∘ p : Surreal.{u} → Surreal.{u}) ≤ max (VR p) (VR q) := by
  rw [vr_composite, vr_p, vr_q, max_self]
  norm_num

/-- A concrete pair of total surreal functions refutes the universal
composition maximum rule for the rank defined above. -/
theorem composition_counterexample :
    ∃ f g : Surreal.{u} → Surreal.{u},
      VR f = 1 ∧ VR g = 1 ∧ VR (f ∘ g) = 2 ∧
      ¬ VR (f ∘ g) ≤ max (VR f) (VR g) :=
  ⟨q, p, vr_q, vr_p, vr_composite, by simpa [max_comm] using maximum_rule_fails⟩

end Dissertation.B060
