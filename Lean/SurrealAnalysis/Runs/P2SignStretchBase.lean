import SurrealAnalysis.Runs.P2SignRunLaw

/-! The only external sign input is the individual omega-map rule. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Stretch
open Ordinal _root_.Order Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero phi phi_normal phi_fixed)
open Dissertation.SurdReview (Prior prior_shorter)
open Omega
variable {x y z : Surreal.{u}} {i j t a : Ordinal.{u}} {s : Bool}

open Veblen
open Dissertation.SurdReview (omegaMap)
open Dissertation.CutReview (om_prior)

def BaseRule : Prop := ∀ x : Surreal.{u}, Individual x (omegaMap x)

theorem total_pre (p : Extends x y) :
    total y (length x) = total x (length x) := by
  apply sum_agree
  intro k h
  rw [weight,weight,count_pre p h.le]

theorem base_cont (base : BaseRule.{u}) : Continuous omegaMap.{u} := by
  intro t v x l h
  refine ⟨fun k => om_prior (h.prior k),?_⟩
  intro j g
  rw [(base x).length_eq,h.size] at g
  letI : Nonempty (Set.Iio t) := ⟨⟨0,l.pos⟩⟩
  rw [(normal_total x).map_iSup,(isNormal_add_right _).map_iSup] at g
  obtain ⟨k,hk⟩ := Ordinal.lt_iSup.mp g
  refine ⟨k,?_⟩
  rw [(base _).length_eq,← total_pre (h.prior k).1]
  exact hk

theorem law_zero (base : BaseRule.{u}) : Law.{u} 0 := by
  constructor
  · rw [phi_base]; exact base_cont base
  intro x s
  rw [phi_base]
  let y := child x s
  have p : Extends x y := (single x s).pre
  have eq : length (omegaMap x) = 1 + total y (length x) :=
    (base x).length_eq.trans (congrArg (1 + ·) (total_pre p).symm)
  have b : length y = succ (length x) := length_child _ _
  have r : length (omegaMap y) = 1 + total y (succ (length x)) := by
    rw [(base _).length_eq,b]
  refine ⟨(om_prior (child_immediate x s).1).1,?_,?_⟩
  · rw [r,eq,total,sum_succ,← add_assoc]
    have e : weight y (length x) = width 0 (count x) s := by
      rw [weight,← count_pre p le_rfl]
      cases s <;> simp [width,minus,count]
    rw [e]
  intro k h g
  rw [eq] at h
  rw [r] at g
  have w := Ordinal.add_sub_cancel_of_le ((Ordinal.le_add_right _ _).trans h)
  rw [← w] at h g ⊢
  exact ((base y).run _ ((lt_succ _).trans_eq b.symm) _
    ((add_le_add_iff_left _).mp h) ((add_lt_add_iff_left _).mp g)).trans (last_sign x s)

end Dissertation.Phase2.Signs.Stretch
