import SurrealAnalysis.Ranks.P2SignRanks

/-! Exact parameter profiles of constants. The least successful test is attained. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

variable (c : Surreal.{u}) (d a : Ordinal.{u})

def cutoff : Ordinal.{u} := sInf {b : Ordinal.{u} | length c < phi (b+1) d}

theorem first : IsLeast {b : Ordinal.{u} | length c < phi (b+1) d} (cutoff c d) := by
  apply isLeast_csInf
  exact ⟨length c,(lt_succ _).trans_le ((index_bound _).trans
    ((phi_normal _).monotone (Ordinal.zero_le d)))⟩

theorem cutoff_le : cutoff c d ≤ a ↔ length c < phi (a+1) d := by
  refine ⟨fun h => ?_,fun h => (first c d).2 h⟩
  have ht : length c < phi (cutoff c d + 1) d := (first c d).1
  exact ht.trans_le (phi_index_mono d (add_le_add_right h _))

theorem constantPVR : PVR (fun _ => c) d = ↑(cutoff c d) := by
  apply rank_ext
  intro b
  rw [pvr_iff,WithTop.coe_le_coe,cutoff_le]
  refine ⟨fun h => h 0 ?_,fun h _ _ => h⟩
  rw [length_zero]
  exact phi_pos zero_lt_one d

theorem constantPBVR : PBVR (fun _ => c) d = ↑(cutoff c d) := by
  apply rank_ext
  intro b
  rw [tail_iff,WithTop.coe_le_coe]
  refine ⟨fun h => (cutoff_le c d b).mpr (h b le_rfl 0 ?_),
    fun h k hk _ _ => (cutoff_le _ _ _).mp (h.trans hk)⟩
  rw [length_zero]
  exact phi_pos (Ordinal.succ_pos b) d

theorem decreasing : Antitone (cutoff c) := by
  intro u v h
  rw [cutoff_le]
  exact ((cutoff_le c u _).mp le_rfl).trans_le ((phi_normal _).monotone h)

theorem eventually_zero (h : length c < d) : cutoff c d = 0 :=
  le_antisymm ((cutoff_le c d 0).mpr (h.trans_le (phi_normal _).le_apply)) (Ordinal.zero_le _)

theorem constantVR : VR (fun _ => c) = PVR (fun _ => c) 0 := by
  apply le_antisymm _ (le_iSup (PVR _) _)
  refine iSup_le fun b => ?_
  simpa only [constantPVR,WithTop.coe_le_coe] using decreasing c (Ordinal.zero_le b)

theorem constantBVR : BVR (fun _ => c) = PBVR (fun _ => c) 0 := by
  apply le_antisymm _ (le_iSup (PBVR _) _)
  refine iSup_le fun b => ?_
  simpa only [constantPBVR,WithTop.coe_le_coe] using decreasing c (Ordinal.zero_le b)

theorem constant_equal : BVR (fun _ => c) = VR (fun _ => c) ∧
    ∀ b, PBVR (fun _ => c) b = PVR (fun _ => c) b := by
  simp only [constantVR,constantBVR,constantPBVR,constantPVR,and_self]
  exact ⟨trivial,fun _ => trivial⟩

theorem epsilon_case :
    BVR (fun _ => toSurreal (eps 0)) = (1 : Rank.{u}) ∧
    VR (fun _ => toSurreal (eps 0)) = (1 : Rank.{u}) := by
  have v : cutoff (toSurreal (eps 0)) (0 : Ordinal.{u}) = 1 := by
    apply le_antisymm
    · rw [cutoff_le,length_ordinal,one_add_one_eq_two]
      exact eps_zero_lt_eps_one.trans eps_one_lt_H
    · apply one_le_iff_pos.mpr
      apply lt_of_not_ge
      rw [ge_iff_le,cutoff_le,length_ordinal,zero_add]
      exact lt_irrefl _
  rw [constantVR,constantBVR,constantPBVR,constantPVR,v,WithTop.coe_one]
  exact ⟨rfl,rfl⟩

end Dissertation.Phase2.Signs.Ranks
