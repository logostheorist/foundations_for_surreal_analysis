import SurrealAnalysis.Exponential.P2LogOmegaUniform
import SurrealAnalysis.BirthdayFields.P2SignInverse
import SurrealAnalysis.Exponential.PositiveMaps
import SurrealAnalysis.Pairs.DyadicProduct

/-! Proposition 23 for the cut itself. Bound the whole family of
options at once, even at a singular epsilon height. The product step
uses the surd theorem through tower_mul. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.LogOmega
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 (length)
open Cuesta (omega_multiple_lt omega_pos)
open Dissertation.CutReview (om_strict)
open scoped Dissertation.Phase2.Cuesta
open Syntax

open Ordinal _root_.Order
open Dissertation.B060 Dissertation.Inverse Signs.Facts

def room (a : Ordinal.{u}) := towerBound (succ a)

def budget (a : Ordinal.{u}) := towerBound (room (room a))

theorem room_mono : StrictMono room.{u} := fun _ _ h => tower_mono (succ_lt_succ h)

theorem budget_mono : StrictMono budget.{u} :=
  fun _ _ h => tower_mono (room_mono (room_mono h))

theorem room_lt (a : Ordinal.{u}) : a < room a :=
  (strict_power _).trans_le (right_le_opow _ one_lt_omega0)

theorem tower_le (a : Ordinal.{u}) : a ≤ towerBound a :=
  (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

theorem finite (a : Ordinal.{u}) (n : ℕ) :
    length (n+1 : Surreal.{u}) < room a := by
  rw [← Nat.cast_succ,(Dissertation.B046.nat_word _).1]
  have l : omega0 ≤ omega0 ^ succ a := by
    simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone
      (show 1 ≤ succ a from one_le_iff_pos.mpr (Ordinal.succ_pos _))
  exact (nat_lt_omega0 _).trans_le (l.trans (right_le_opow _ one_lt_omega0))

theorem gap_budget {a : Ordinal.{u}} {x y : Surreal.{u}}
    (p : length x ≤ a) (q : length y ≤ a) (n : ℕ) : length (gap (x-y) n) < budget a := by
  have d : length (x-y) < room a := by
    rw [sub_eq_add_neg]
    apply tower_add (p.trans_lt (room_lt _))
    rw [length_neg]
    exact q.trans_lt (room_lt _)
  have i : length (n+1 : Surreal.{u})⁻¹ < room (room a) :=
    (inverse_bound _).trans_lt (room_mono (finite a n))
  have t : length ((x-y)/(n+1 : Surreal)) < room (room a) := by
    rw [div_eq_mul_inv]
    exact tower_mul (d.trans (room_lt _)) i
  exact (omega_upper _).trans_lt (((isNormal_opow one_lt_omega0).strictMono t).trans_le
    (right_le_opow _ one_lt_omega0))

theorem length_bound (x : Surreal.{u}) : length (L x) ≤ budget (length x) := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    have short (y) (p : Prior y x) : length (L y) < budget (length x) :=
      (ih y (prior_shorter p)).trans_lt (budget_mono (prior_shorter p))
    have nat (n : ℕ) : length (n+1 : Surreal.{u}) < budget (length x) :=
      ((finite _ n).trans (room_lt _)).trans_le (tower_le _)
    apply cut_bound (canonical_value x)
    · rintro _ (⟨y,p,n,rfl⟩|⟨y,p,n,rfl⟩)
      · exact tower_add (short y p.1) (nat n)
      rw [sub_eq_add_neg]
      apply tower_add (short y p.1)
      rw [length_neg]
      exact gap_budget (prior_shorter p.1).le le_rfl n
    rintro _ (⟨y,p,n,rfl⟩|⟨y,p,n,rfl⟩)
    · rw [sub_eq_add_neg]
      apply tower_add (short y p.1)
      rw [length_neg]
      exact nat n
    exact tower_add (short y p.1) (gap_budget le_rfl (prior_shorter p.1).le n)

theorem preserves {T : Ordinal.{u}} (h : omega0 ^ T = T) : Preserves L T := by
  have step {a} (p : a < T) : room a < T :=
    (tower_mono ((epsilon_limit h).succ_lt p)).trans_eq (epsilon_tower h)
  intro x p
  exact (length_bound x).trans_lt ((tower_mono (step (step p))).trans_eq (epsilon_tower h))

theorem ranks : VR L.{u} = 0 ∧ BVR L.{u} = 0 :=
  ⟨(zero_vr _).mpr (fun i => preserves (eps_omega_fixed i)),
   (zero_bvr _).mpr (fun i => preserves (eps_omega_fixed i))⟩

end Dissertation.Phase2.Compounds.LogOmega
