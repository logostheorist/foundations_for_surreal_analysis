import SurrealAnalysis.Cuts.BirthdayCuts
import SurrealAnalysis.NormalForms.Translation

/-! B166. Insert one simplest separator at a time. The enumeration order
is independent of the order which the map must preserve. -/
noncomputable section
universe u
namespace Dissertation.InitialOrders
open Dissertation.B045.Address Dissertation.B025 Dissertation.SurdReview
open Dissertation.B060 (length)

variable {A : Type u} [LinearOrder A]
local infix:50 " ≺ₑ " => WellOrderingRel

private def sides (a : A) (g : (b : A) → b ≺ₑ a → Surreal.{u}) : Sides.{u} :=
  ⟨Set.range (fun b : {b : A // b ≺ₑ a ∧ b < a} => g b.1 b.2.1),
   Set.range (fun b : {b : A // b ≺ₑ a ∧ a < b} => g b.1 b.2.1)⟩

private def earlier : WellFounded (WellOrderingRel (α := A)) := IsWellFounded.wf

def insertMap : A → Surreal.{u} :=
  earlier.fix (C := fun _ => Surreal.{u})
    (fun a g => Classical.epsilon (Presents (sides a g)))

private def bounds (a : A) := sides a (fun b _ => insertMap b)

private theorem at_step (a : A) : Presents (bounds a) (insertMap a) := by
  induction a using earlier.induction with
  | h a ih =>
    have sep : Separated (bounds a) := by
      rintro _ ⟨⟨b,hb,ba⟩,rfl⟩ _ ⟨⟨c,hc,ac⟩,rfl⟩
      have bc := ba.trans ac
      rcases trichotomous_of WellOrderingRel b c with e | e | e
      · exact (ih c hc).1.1 _ ⟨⟨b,e,bc⟩,rfl⟩
      · exact (bc.ne e).elim
      · exact (ih b hb).1.2 _ ⟨⟨c,e,bc⟩,rfl⟩
    haveI : Small.{u} (bounds a).L := by unfold bounds sides; dsimp; infer_instance
    haveI : Small.{u} (bounds a).R := by unfold bounds sides; dsimp; infer_instance
    unfold insertMap
    rw [WellFounded.fix_eq]
    exact Classical.epsilon_spec (small_value sep).exists

theorem strict : StrictMono (insertMap : A → Surreal.{u}) := by
  intro a b h
  rcases trichotomous_of WellOrderingRel a b with e | e | e
  · exact (at_step b).1.1 _ ⟨⟨a,e,h⟩,rfl⟩
  · exact (h.ne e).elim
  · exact (at_step a).1.2 _ ⟨⟨b,e,h⟩,rfl⟩

theorem initial (a : A) (p : Surreal.{u}) (pre : Extends p (insertMap a)) :
    p ∈ Set.range (insertMap : A → Surreal.{u}) := by
  induction a using earlier.induction with
  | h a ih =>
    have self (x : Surreal.{u}) : Extends x x := ⟨le_rfl,fun _ _ => rfl⟩
    by_cases s : Between (bounds a) p
    · exact ⟨a,prefix_unique (self _) pre ((at_step a).2 _ s |>.antisymm pre.1)⟩
    unfold Between at s
    rw [not_and_or] at s
    push_neg at s
    rcases s with ⟨_,⟨⟨b,e,ba⟩,rfl⟩,hp⟩ | ⟨_,⟨⟨b,e,ab⟩,rfl⟩,hp⟩
    · exact ih b e (interval_prefix hp (strict ba).le (self _) pre)
    · exact ih b e (interval_prefix (strict ab).le hp pre (self _))

theorem order_obstruction :
    (¬ ∃ x : ℤ, 0 < x ∧ x < 1) ∧ (∃ x : ℚ, 0 < x ∧ x < 1) ∧
    StrictMono (fun n : ℤ => 2*n) ∧ ∃ x : ℤ, 2*0 < x ∧ x < 2*1 := by
  refine ⟨?_,⟨1/2,by norm_num⟩,?_,⟨1,by norm_num⟩⟩
  · rintro ⟨x,h,k⟩
    omega
  · intro a b h
    exact mul_lt_mul_of_pos_left h (by decide : (0 : ℤ) < 2)

theorem no_real_back_step : ¬ ∃ x : ℝ, ∀ n : ℕ, (n : ℝ) < x := by
  rintro ⟨x,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact (h n).asymm hn

#print axioms strict
#print axioms initial
#print axioms order_obstruction
#print axioms no_real_back_step
end Dissertation.InitialOrders
