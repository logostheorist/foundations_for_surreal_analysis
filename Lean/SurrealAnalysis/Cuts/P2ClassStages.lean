import SurrealAnalysis.Gaps.P2CuestaExamples
import SurrealAnalysis.NormalForms.P2ReciprocalLength
import SurrealAnalysis.Cuts.P2CuestaSections
import SurrealAnalysis.LocalCuts.Trace
import SurrealAnalysis.Gaps.Analytic

/-! Game bounds, side predicates on strict trees and the dyadic split. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Stages
open Ordinal SetTheory Dissertation.B025 Dissertation.SurdReview
open Dissertation.B060 (length length_zero)
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Measures
open scoped Dissertation.Phase2.Cuesta

theorem game_bounds (G : Game.{u}) :
    ∃ a : Ordinal.{u}, -a.toGame ≤ G ∧ G ≤ a.toGame :=
  ⟨G.birthday, G.neg_birthday_le, G.le_birthday⟩

def restrictSides (A : Sides.{u}) (t : Ordinal.{u}) : Sides.{u} :=
  ⟨{x | length x < t ∧ x ∈ A.L}, {x | length x < t ∧ x ∈ A.R}⟩

theorem small_sides (A : Sides.{u}) (t : Ordinal.{u}) :
    Small.{u} (restrictSides A t).L ∧ Small.{u} (restrictSides A t).R :=
  ⟨stage_small _ t (fun _ h => h.1),stage_small _ t (fun _ h => h.1)⟩

theorem recover (A : Sides.{u}) (x : Surreal.{u}) :
    Between A x ↔ ∀ t, Between (restrictSides A t) x :=
  ⟨fun h _ => ⟨fun _ p => h.1 _ p.2,fun _ p => h.2 _ p.2⟩,
   fun h => ⟨fun y p => (h _).1 y ⟨Order.lt_succ (length y),p⟩,
     fun y p => (h _).2 y ⟨Order.lt_succ (length y),p⟩⟩⟩

theorem strict_sides (x : Surreal.{u}) (t : Ordinal.{u}) :
    restrictSides (strict x) t = splitAt t x := rfl

theorem branch (A : Sides.{u}) (s : Separated A) (e : Exhaustive A) :
    ∃ f : Ordinal.{u} → Surreal.{u},
      (∀ t, length (f t) = t ∧ restrictSides A t = splitAt t (f t)) ∧
      ∀ t v, t ≤ v → Extends (f t) (f v) := by
  have d : LowerSet (· ∈ A.L) := fun a b h hb =>
    (e a).resolve_right fun ha => h.not_le (s b hb a ha).le
  refine ⟨fun t => mark t d,fun t => ⟨(mark_spec t d).1,?_⟩,
    fun _ _ h => (mark_prefix d d h).mpr (fun _ _ => Iff.rfl)⟩
  rw [← (mark_spec t d).2]
  apply sides_ext
  · exact fun _ => Iff.rfl
  intro y
  exact and_congr_right fun _ => ⟨fun r l => (s y l y r).false,fun l => (e y).resolve_left l⟩

/-- Conversely a full branch decides each comparison once the test
point occurs. The class predicates are external to each stage. -/
theorem section_of_branch (f : Ordinal.{u} → Surreal.{u})
    (l : ∀ t, length (f t) = t) (c : ∀ t v, t ≤ v → Extends (f t) (f v)) :
    ∃ A : Sides.{u}, Separated A ∧ Exhaustive A ∧
      ∀ t, restrictSides A t = splitAt t (f t) := by
  let P (x : Surreal.{u}) := ∃ t, length x < t ∧ x < f t
  have test (x : Surreal.{u}) (t : Ordinal.{u}) (h : length x < t) : P x ↔ x < f t := by
    refine ⟨?_,fun a => ⟨t,h,a⟩⟩
    rintro ⟨v,b,a⟩
    have z := birthday_cone.mpr (c v (max t v) (le_max_right _ _))
    have y := birthday_cone.mpr (c t (max t v) (le_max_left _ _))
    rw [l] at z y
    rcases lt_trichotomy x (f t) with u|u|u
    · exact u
    · exact (h.ne ((congrArg length u).trans (l t))).elim
    exact ((y.2 x ⟨h,u⟩).not_le (z.1 x ⟨b,a⟩).le).elim
  refine ⟨⟨{x | P x},{x | ¬ P x}⟩,?_,fun x => Classical.em (P x),?_⟩
  · intro x hx y hy
    let t := Order.succ (max (length x) (length y))
    have b : length y < t := (le_max_right _ _).trans_lt (Order.lt_succ _)
    exact lt_of_lt_of_le ((test x t ((le_max_left _ _).trans_lt (Order.lt_succ _))).mp hx)
      (le_of_not_gt fun h => hy ((test y t b).mpr h))
  intro t
  apply sides_ext
  · exact fun x => and_congr_right (test x t)
  intro x
  apply and_congr_right
  intro h
  change ¬ P x ↔ f t < x
  rw [test x t h,not_lt]
  exact ⟨fun p => lt_of_le_of_ne p fun e => h.ne ((congrArg length e.symm).trans (l t)), LT.lt.le⟩

theorem nested_halves :
    let A : Sides.{u} := ⟨{0},{1}⟩
    let B : Sides.{u} := ⟨{1/4},{3/4}⟩
    Presents A (1/2) ∧ Presents B (1/2) ∧ Between A (1/4) ∧ ¬ Between B (1/4) := by
  intro A B
  refine ⟨⟨by norm_num [Between,A],fun y h => ?_⟩,
    ⟨by norm_num [Between,B],fun y h => ?_⟩,by norm_num [Between,A],by norm_num [Between,B]⟩
  · rw [half_length]
    exact interior_length (h.1 _ rfl) (h.2 _ rfl)
  rw [half_length]
  exact interior_length (lt_trans (by norm_num : (0 : Surreal.{u}) < 1/4) (h.1 _ rfl))
    (lt_trans (h.2 _ rfl) (by norm_num : (3/4 : Surreal.{u}) < 1))

local notation "w" => Ordinal.toSurreal omega0

theorem dyadic_split :
    Presents (restrictSides (lowerBank (0 : Surreal.{u})) omega0) (1 / w) ∧
    IsGreatest (restrictSides (lowerBank (0 : Surreal.{u})) omega0).L 0 ∧
    ∃ s : Separated (lowerBank (0 : Surreal.{u})), analytic (N _ s) = .num 0 := by
  obtain ⟨s,_,_,a,_⟩ := banks_collapse (0 : Surreal.{u})
  refine ⟨?_,⟨⟨length_zero.trans_lt omega0_pos,show (0 : Surreal.{u}) ≤ 0 from le_rfl⟩,fun _ h => h.2⟩,s,a⟩
  rw [one_div]
  have l := omega_reciprocal.{u}.2.1
  have p : 0 < (w : Surreal.{u})⁻¹ := inv_pos.mpr
    (Dissertation.B049.emb_zero.symm.trans_lt (toSurreal.strictMono omega0_pos))
  have r (y : Surreal.{u}) (hy : length y < omega0) (pos : 0 < y) : (w : Surreal.{u})⁻¹ < y := by
    by_contra! h
    have k : Extends (w : Surreal.{u})⁻¹ y := by
      rw [← omega_one,← omega_neg,← emb_unit] at h ⊢
      have m := Reciprocal.shortest 1 0 pos
      rw [Dissertation.B045.Scale.part_zero] at m
      exact m h
    exact hy.not_le (l.symm.trans_le k.1)
  refine ⟨⟨fun _ h => lt_of_le_of_lt h.2 p,fun y h => r y h.1 h.2⟩,?_⟩
  intro y h
  rw [l]
  apply le_of_not_gt
  intro hy
  have pos := h.1 0 ⟨length_zero.trans_lt omega0_pos,show (0 : Surreal.{u}) ≤ 0 from le_rfl⟩
  exact (h.2 y ⟨hy,pos⟩).false

end Dissertation.Phase2.Stages
