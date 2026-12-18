import SurrealAnalysis.Hierarchy.P2SignVeblenSyntax

/-! Explicit finite and transfinite upper bounds on generations.
No minimality assertion is made. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

open Dissertation.SurdReview.Genetic
open Generation (stage least fresh)
open Compounds.Syntax

def day (a : Ordinal.{u}) := if a < omega0 then succ a else a

theorem day_pos (a : Ordinal.{u}) : 0 < day a := by
  rw [day]
  split
  · exact Ordinal.succ_pos _
  next e => exact omega0_pos.trans_le (le_of_not_gt e)

theorem day_strict : StrictMono day.{u} := by
  intro a b l
  by_cases h : b < omega0
  · rw [day,day,if_pos h,if_pos (l.trans h)]
    exact succ_lt_succ l
  rw [day,day,if_neg h]
  split
  · next k => exact (isLimit_omega0.succ_lt k).trans_le (le_of_not_gt h)
  exact l

theorem day_zero : day.{u} 0 = 1 := by
  rw [day,if_pos omega0_pos,← Ordinal.add_one_eq_succ,zero_add]

theorem day_recurrence (a : Ordinal.{u}) (h : 0 < a) :
    day a = blsub.{u,u} a (fun b _ => day b) := by
  apply le_antisymm
  · have u : a ≤ blsub.{u,u} a (fun b _ => day b) := by
      by_contra! l
      have b := lt_blsub.{u,u} (fun b _ => day b) _ l
      exact b.not_le (day_strict.le_apply)
    rw [day]
    split
    next k =>
      obtain ⟨n,e⟩ := lt_omega0.mp k
      subst a
      cases n with
      | zero => simp at h
      | succ n =>
        have l := lt_blsub.{u,u} (fun b _ => day b) (n : Ordinal.{u})
          (show (n : Ordinal.{u}) < ((n+1 : ℕ) : Ordinal.{u}) by rw [Nat.cast_succ]; exact lt_succ _)
        rw [day,if_pos (nat_lt_omega0 _)] at l
        rw [succ_le_iff,Nat.cast_succ]
        exact l
    exact u
  exact Ordinal.blsub_le fun b hb => day_strict hb

theorem at_word {a : Ordinal.{u}} {G : Idx a → Unary.{u}}
    (h : ∀ i, stage (day (atIndex i).val) 1 (liftOne (G i))) (w : List (Idx a)) :
    previous stage (day a) 1 (stock G w) := by
  induction w with
  | nil => exact ⟨0,day_pos _,(Generation.at_zero _ _).mpr (.coord 0)⟩
  | cons i w ih =>
    obtain ⟨b,hb,s⟩ := ih
    refine ⟨max (day (atIndex i).val) b,max_lt (day_strict (atIndex i).property) hb,?_⟩
    exact Generation.hierarchy.subst (v := fun _ => stock G w)
      (Generation.hierarchy.mono (le_max_left _ _) (h i))
      (fun _ => Generation.hierarchy.mono (le_max_right _ _) s)

theorem Canonical.stage {F : Maps.{u}} (k : Canonical F) (a : Ordinal.{u}) :
    Generation.stage (day a) 1 (liftOne (F a)) := by
  induction a using Ordinal.induction with
  | h a ih =>
    refine (Generation.positive _ (day_pos _) _ _).mpr (.base (.base (.inr (.base ?_))))
    rcases (Ordinal.zero_le a).eq_or_lt with e|h
    · subst a
      rw [k.base]
      exact ⟨_,_,ids,fun _ => ⟨0,day_pos _,(Generation.at_zero _ _).mpr (.coord _)⟩,_,omega_accepted⟩
    exact ⟨_,_,stock (earlier F a),at_word (fun i => ih _ (atIndex i).property),_,k.accepted h⟩

theorem Canonical.generation {F : Maps.{u}} (k : Canonical F) (a : Ordinal.{u}) :
    Generated (liftOne (F a)) ∧ least (liftOne (F a)) ≤ day a :=
  ⟨Generation.stage_sound (k.stage a),(Generation.stage_iff ⟨_,k.stage a⟩).mp (k.stage a)⟩

end Dissertation.Phase2.Signs.Veblen
