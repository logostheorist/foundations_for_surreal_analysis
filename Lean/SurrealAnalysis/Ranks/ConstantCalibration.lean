import SurrealAnalysis.Ranks.CompositionBounds

/-!
# Constant-map calibration for the B060 walkthrough

The constant functions with values H=phi_2(0) and K=phi_2(H) both
have global rank two, witnessed already at parameter zero. This
contrasts with the corresponding gated step functions of rank one.
Run `lake env lean SurrealAnalysis/Ranks/ConstantCalibration.lean` to check the file and
print both theorem axiom dependencies.
-/

noncomputable section
universe u
namespace Dissertation.B060
open Ordinal SetTheory
abbrev constant (c : Surreal.{u}) : Surreal.{u} → Surreal.{u} := fun _ => c
lemma const_bound_two_H : Bound (constant (Ordinal.toSurreal (H : Ordinal.{u}))) 2 := by
  intro gamma
  apply (partial_two_iff _ _).mpr
  intro _ _
  rw [rho_H]
  exact (H_lt_K.trans K_lt_eta_zero).trans_le ((phi_normal 3).monotone (Ordinal.zero_le gamma))
lemma const_bound_two_K : Bound (constant (Ordinal.toSurreal (K : Ordinal.{u}))) 2 := by
  intro gamma
  apply (partial_two_iff _ _).mpr
  intro _ _
  rw [rho_K]
  exact K_lt_eta_zero.trans_le ((phi_normal 3).monotone (Ordinal.zero_le gamma))
lemma const_H_pvr_zero : PVR (constant (Ordinal.toSurreal (H : Ordinal.{u}))) 0 = 2 := by
  apply rank_eq_of_least
  apply least_two (const_bound_two_H 0)
  · intro h
    have hb := (partial_zero_iff _ _).mp h 0 (by rw [length_zero]; exact phi_pos zero_lt_one 0)
    change rho (Ordinal.toSurreal H) < eps 0 at hb
    rw [rho_H] at hb
    exact (not_lt_of_ge (eps_zero_lt_eps_one.trans eps_one_lt_H).le) hb
  · intro h
    have hb := (partial_one_iff _ _).mp h 0 (by rw [length_zero]; exact phi_pos zero_lt_one 0)
    change rho (Ordinal.toSurreal H) < H at hb
    rw [rho_H] at hb
    exact (lt_irrefl H) hb
lemma const_K_pvr_zero : PVR (constant (Ordinal.toSurreal (K : Ordinal.{u}))) 0 = 2 := by
  apply rank_eq_of_least
  apply least_two (const_bound_two_K 0)
  · intro h
    have hb := (partial_zero_iff _ _).mp h 0 (by rw [length_zero]; exact phi_pos zero_lt_one 0)
    change rho (Ordinal.toSurreal K) < eps 0 at hb
    rw [rho_K] at hb
    exact (not_lt_of_ge (eps_zero_lt_eps_one.trans (eps_one_lt_H.trans H_lt_K)).le) hb
  · intro h
    have hb := (partial_one_iff _ _).mp h 0 (by rw [length_zero]; exact phi_pos zero_lt_one 0)
    change rho (Ordinal.toSurreal K) < H at hb
    rw [rho_K] at hb
    exact (not_lt_of_gt H_lt_K) hb
theorem constant_H_rank : VR (constant (Ordinal.toSurreal (H : Ordinal.{u}))) = 2 :=
  vr_eq_of_bound_and_witness const_bound_two_H const_H_pvr_zero
theorem constant_K_rank : VR (constant (Ordinal.toSurreal (K : Ordinal.{u}))) = 2 :=
  vr_eq_of_bound_and_witness const_bound_two_K const_K_pvr_zero
#print axioms constant_H_rank
#print axioms constant_K_rank
end Dissertation.B060
