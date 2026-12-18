import SurrealAnalysis.ExponentTheory.Diagram

/-! Revision 141. Logic and the omega-map estimate for item (15).
The two exponential inputs from Gonshor are explicit hypotheses. -/
noncomputable section
universe u
namespace Dissertation.ExponentGuard
open Dissertation.B047 Dissertation.SurdReview Dissertation.LeaderGraph Dissertation.ExpDiagram
local notation "W" => omegaMap

def Guard (x y : Surreal.{u}) : Prop := -1 < y ∧ y < 0 ∧ W y < x ∧ x < 1

def Old (E : Surreal.{u} → Surreal.{u}) : Prop :=
  ∀ x, ∃ y, Guard x y → E (W x) = W (W x)

def Revised (E : Surreal.{u} → Surreal.{u}) : Prop :=
  ∀ x y, Guard x y → E (W x) = W (W x)

theorem vacuous (E : Surreal.{u} → Surreal.{u}) : Old E :=
  fun _ => ⟨0,fun h => (lt_irrefl _ h.2.1).elim⟩

theorem universal_iff (E : Surreal.{u} → Surreal.{u}) :
    Revised E ↔ ∀ x, (∃ y, Guard x y) → E (W x) = W (W x) :=
  ⟨fun h x p => p.elim (h x),fun h x y p => h x ⟨y,p⟩⟩

/-- Strict exponent separation dominates every finite multiple. -/
theorem gap {s t : Surreal.{u}} (h : s < t) (n : ℕ) :
    (n : Surreal.{u}) * W s < W t := by
  apply lt_of_not_ge
  intro le
  have ps : 0 < W s := (onto s).choose.pos
  have pt : 0 < W t := (onto t).choose.pos
  exact scale_order h ⟨n,by rwa [abs_of_pos ps,abs_of_pos pt]⟩

/-- A genuine instance of the guard with x = 1/2, y = -1/2. -/
theorem active_instance :
    Guard (Surreal.powHalf.{u} 1) (-Surreal.powHalf 1) := by
  have h := Surreal.double_powHalf_succ_eq_powHalf.{u} 0
  rw [Surreal.powHalf_zero] at h
  have neg : -Surreal.powHalf.{u} 1 < 0 := by linarith
  have g := gap neg 2
  rw [unit,Nat.cast_ofNat] at g
  exact ⟨by linarith,neg,by linarith,by linarith⟩

/-- This comparison concerns the isolated axiom, without the other axioms. -/
theorem strict_change : ∃ E : Surreal.{u} → Surreal.{u}, Old E ∧ ¬ Revised E := by
  refine ⟨fun _ => 0,vacuous _,fun h => ?_⟩
  have eq := h _ _ active_instance
  have p : 0 < W (W (Surreal.powHalf.{u} 1)) := (onto _).choose.pos
  exact p.ne eq

/-- The fixed-point input is just 10.20(1) with ordinal upper bound one.
Relation is 10.11 on positive inputs. No value of g at zero is used. -/
theorem guarded_identity {E g : Surreal.{u} → Surreal.{u}}
    (fixed : ∀ x : Surreal.{u}, 0 < x → x < 1 →
      (∀ n : ℕ, 0 < n → (n : Surreal.{u}) * W (-1) < x) → g x = x)
    (rel : Relation E g) : Revised E := by
  rintro x y ⟨lo,_,lt,hi⟩
  have px : 0 < x := (show 0 < W y from (onto y).choose.pos).trans lt
  have eq := fixed x px hi (fun n _ => (gap lo n).trans lt)
  rw [rel x px,eq]

end Dissertation.ExponentGuard

#print axioms Dissertation.ExponentGuard.vacuous
#print axioms Dissertation.ExponentGuard.universal_iff
#print axioms Dissertation.ExponentGuard.gap
#print axioms Dissertation.ExponentGuard.active_instance
#print axioms Dissertation.ExponentGuard.strict_change
#print axioms Dissertation.ExponentGuard.guarded_identity
