import SurrealAnalysis.Hierarchy.P2SignCalibration
import SurrealAnalysis.Compounds.P2CompoundExactGrid

/-! First successful tests miss the true tail rank even for a generated
threshold. The threshold and outputs are the concrete B060 functions. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

open Compounds.Syntax (generated_step)
open Dissertation.Selectors (step)

theorem generated_gate (a b : Surreal.{u}) :
    Compounds.Syntax.Generated (liftOne (fun x => if a ≤ x then b else 0)) := by
  have e : (fun x => if a ≤ x then b else 0) = (fun x => b * step (x-a)) := by
    funext x
    simp only [step,sub_neg]
    rcases lt_or_ge x a with h|h
    · simp [h,h.not_le]
    · simp [h,not_lt_of_ge h]
  rw [e]
  exact Compounds.Syntax.Generated.mul (.literal _)
    (.comp (a := fun _ x => x 0 - a) generated_step
      (fun _ => Compounds.Syntax.Generated.sub (.coord _) (.literal _)))

theorem generated_p : Compounds.Syntax.Generated (liftOne p.{u}) := generated_gate _ _
theorem generated_q : Compounds.Syntax.Generated (liftOne q.{u}) := generated_gate _ _

def firstSuccess (d : Ordinal.{u}) :=
  sInf {a : Ordinal.{u} | Preserves p (phi (a+1) d)}

theorem initial : Preserves (p.{u}) (phi (0+1) 0) := by
  rw [zero_add]
  intro x hx
  rw [p_below (lt_ordinal_of_length_lt hx),length_zero]
  exact phi_pos zero_lt_one 0

theorem subsequent (d : Ordinal.{u}) (h : 0 < d) : Preserves p (phi (1+1) d) := by
  intro x _
  rw [one_add_one_eq_two,p]
  split
  · rw [length_ordinal]
    exact (phi_normal _).strictMono h
  rw [length_zero]
  exact phi_pos (by norm_num) d

theorem first_min (d : Ordinal.{u}) :
    IsLeast {a : Ordinal.{u} | Preserves p (phi (a+1) d)} (firstSuccess d) := by
  apply isLeast_csInf
  rcases (Ordinal.zero_le d).eq_or_lt with rfl|h
  · exact ⟨0,initial⟩
  exact ⟨1,subsequent d h⟩

theorem first_zero : firstSuccess.{u} 0 = 0 :=
  le_antisymm ((first_min _).2 initial) (Ordinal.zero_le _)

theorem first_bounded :
    (⨆ d : Ordinal.{u}, (↑(firstSuccess d) : WithTop Ordinal.{u})) ≤ 1 := by
  apply iSup_le
  intro d
  rcases (Ordinal.zero_le d).eq_or_lt with rfl|h
  · rw [first_zero]
    exact bot_le
  exact WithTop.coe_le_coe.mpr ((first_min d).2 (subsequent d h))

theorem failed : ¬ Preserves (p.{u}) (phi (1+1) 0) := by
  rw [one_add_one_eq_two]
  intro h
  have e := h (toSurreal (eps 0)) (by rw [length_ordinal]; exact eps_zero_lt_eps_one.trans eps_one_lt_H)
  rw [p,if_pos le_rfl,length_ordinal] at e
  exact lt_irrefl _ e

theorem p_ranks : PBVR p.{u} 0 = 2 ∧ BVR p.{u} = 2 := by
  have l : (2 : Rank.{u}) ≤ PBVR p 0 := by
    have t : ↑((1 : Ordinal.{u})+1) ≤ PBVR p 0 := by
      rw [succ_iff,tail_iff]
      exact fun h => failed (h 1 le_rfl)
    simpa only [WithTop.coe_add,WithTop.coe_one,one_add_one_eq_two] using t
  have h : BVR p.{u} ≤ 2 := by
    have t := (bridge p.{u}).2
    rwa [vr_p,one_add_one_eq_two] at t
  have k : PBVR p.{u} 0 ≤ BVR p := le_iSup (PBVR p) 0
  exact ⟨le_antisymm (k.trans h) l,le_antisymm h (l.trans k)⟩

theorem p_tail : ∀ b ≥ (2 : Ordinal.{u}), Preserves p (phi (b+1) 0) := by
  apply (tail_iff _ _ 2).mp
  rw [p_ranks.1]
  norm_num

theorem p_witness : ¬ Preserves p (eps (eps (0 : Ordinal.{u})+1)) := by
  have l : eps (0 : Ordinal.{u}) < H := eps_zero_lt_eps_one.trans eps_one_lt_H
  have v : eps (0 : Ordinal.{u})+1 < H := by
    have e : omega0 ^ (H : Ordinal.{u}) = H := by
      simpa only [H,zeta,one_add_one_eq_two] using height_fixed (1 : Ordinal.{u}) 0
    exact (Facts.epsilon_limit e).succ_lt l
  intro h
  have e := h (toSurreal (eps 0)) (by
    rw [length_ordinal]
    exact (lt_succ _).trans_le (phi_normal _).le_apply)
  rw [p,if_pos le_rfl,length_ordinal] at e
  exact e.not_le (((phi_normal 1).strictMono v).le.trans_eq eps_H)

theorem partial_gap : PVR p.{u} 0 + 1 < PBVR p.{u} 0 := by
  rw [pvr_p_zero,p_ranks.1,zero_add]
  norm_num

end Dissertation.Phase2.Signs.Ranks
