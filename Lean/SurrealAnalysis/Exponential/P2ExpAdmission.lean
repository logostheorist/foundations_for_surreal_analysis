import SurrealAnalysis.Exponential.P2ExpRule
import SurrealAnalysis.Uniformity.P2CompoundBracket

/-! Match the syntax to the sets in B073 on every small presentation.
Gonshor's guarded presentation and the monomial identity on positive
ordinal exponents are explicit inputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.GuardComparison Dissertation.ExpOptions
open scoped Dissertation.Phase2.Cuesta
open Syntax

open Signs.Growth (g g_ordinal)
variable {x : Inputs.{u} 1} {C : Fin 1 → Sides.{u}}

private theorem constant_supply {t : Fraction 1 ar.{u}} {b : Bool}
    (m : t.slots = {(0,b)}) {a : Surreal.{u}} (h : a ∈ side (C 0) b) :
    Allowed C t.slots (fun _ => a) := by
  rw [m]
  exact fun _ e => by cases e; exact h

theorem output (E : Surreal.{u} → Surreal.{u}) (p : Eval.SetInput C x) :
    Eval.output (rule.eval stock (liftOne E)) p =
      total (lowerFamily E (x 0) (C 0) true) (upperOdd E (x 0) (C 0)) (cap (x 0)) := by
  unfold Eval.output Syntax.Rule.eval Dissertation.ExpOptions.total
  dsimp only
  congr 1
  · ext z
    rw [mem_iff]
    constructor
    · rintro ⟨(_|⟨⟨_|_,n⟩⟩),v,t,rfl⟩
      · left; left
        change (0 : Surreal.{u}) / 1 = 0
        exact zero_div _
      · change Allowed C (lower n).slots v at t
        rw [(masks n).1] at t
        refine .inl (.inr ⟨_,t _ rfl,n,?_⟩)
        dsimp only [rule]
        rw [lower_value,div_mul_cancel₀ _ (F_pos _).ne']
      change Allowed C (lowerOdd n).slots v at t
      rw [(masks n).2.1] at t
      refine .inr ⟨_,t _ rfl,n,?_⟩
      dsimp only [rule,if_true]
      rw [odd_value,div_mul_cancel₀ _ (F_pos _).ne',if_pos rfl]
    rintro ((rfl|⟨a,h,n,e⟩)|⟨a,h,n,e⟩)
    · refine ⟨none,fun _ => 0,?_,?_⟩
      · simp [rule,Allowed,Fraction.slots,Polynomial.slots]
      exact zero_div _
    · refine ⟨some ⟨false,n⟩,fun _ => a,constant_supply (masks n).1 h,?_⟩
      dsimp only [rule]
      rw [lower_value]
      exact (div_eq_iff (F_pos n).ne').mpr e.symm
    refine ⟨some ⟨true,n⟩,fun _ => a,constant_supply (masks n).2.1 h,?_⟩
    dsimp only [rule]
    rw [odd_value]
    simp only [if_true] at e
    exact (div_eq_iff (F_pos _).ne').mpr e.symm
  ext z
  rw [mem_iff]
  constructor
  · rintro ⟨⟨⟨_|_,n⟩⟩,v,t,rfl⟩
    · change Allowed C (quotient n).slots v at t
      rw [(masks n).2.2.2] at t
      refine .inr ⟨_,_,⟨_,t _ rfl,n,rfl,rfl⟩,?_⟩
      dsimp [rule]
      rw [quotient_value,div_mul_cancel₀ _ (denominator_pos _).ne']
    change Allowed C (upper n).slots v at t
    rw [(masks n).2.2.1] at t
    have h := (p.1 0).1.2 _ (t _ rfl)
    refine .inl ⟨_,t _ rfl,n,?_⟩
    dsimp [rule]
    rw [upper_value _ _ _ _ h,div_mul_cancel₀ _ ((F_pos n).trans_le
      (even_or_odd (sub_nonneg.mpr h.le) n)).ne']
  rintro (⟨a,h,n,e⟩|⟨_,_,⟨a,h,n,rfl,rfl⟩,e⟩)
  · refine ⟨⟨true,n⟩,fun _ => a,constant_supply (masks n).2.2.1 h,?_⟩
    have w := (p.1 0).1.2 _ h
    dsimp [rule]
    rw [upper_value _ _ _ _ w]
    exact (div_eq_iff ((F_pos n).trans_le (even_or_odd (sub_nonneg.mpr w.le) n)).ne').mpr e.symm
  refine ⟨⟨false,n⟩,fun _ => a,constant_supply (masks n).2.2.2 h,?_⟩
  dsimp [rule]
  rw [quotient_value]
  exact (div_eq_iff (denominator_pos _).ne').mpr e.symm

variable {E : Surreal.{u} → Surreal.{u}}

def GuardedCut (E : Surreal.{u} → Surreal.{u}) :=
  ∀ (x : Surreal.{u}) (A : Sides.{u}), Presents A x → Small.{u} A.L → Small.{u} A.R →
    Presents (guarded (lowerFamily E x A false) (upperOdd E x A)) (E x)

theorem positive (h : GuardedCut E) (a : Surreal.{u}) : 0 < E a := by
  have c := Eval.canonical_input (fun _ : Fin 1 => a)
  exact (h a _ (c.1 0) (c.2.1 0) (c.2.2 0)).1.1 _ (.inl (.inl rfl))

theorem strict (h : GuardedCut E) : StrictMono E := by
  intro a b l
  have p := Eval.enlarged_input (x := fun _ : Fin 1 => b) (y := fun _ => a)
    (z := fun _ => b+1) (fun _ => l) (fun _ => lt_add_of_pos_right _ zero_lt_one)
  apply (h b _ (p.1 0) (p.2.1 0) (p.2.2 0)).1.1
  exact .inl (.inr ⟨a,.inl rfl,0,by simp [F,P]⟩)

def OrdinalIdentity (E : Surreal.{u} → Surreal.{u}) :=
  ∀ a : Ordinal.{u}, 0 < Ordinal.toSurreal a →
    E (omegaMap (Ordinal.toSurreal a)) = omegaMap (omegaMap (g (Ordinal.toSurreal a)))

theorem below_cap (h : GuardedCut E) (m : OrdinalIdentity E) (a : Surreal.{u}) :
    E a < cap a := by
  have c := (ceiling a).choose_spec
  exact upper_bound (strict h) Dissertation.ExpDiagram.increasing.monotone c.2.2
    (ordinal_le_omega _) (g_bound g_ordinal _ c.2.1) (m _ c.2.1)

theorem accepted (h : GuardedCut E) (bound : ∀ x, E x < cap x) :
    Accepted stock rule (liftOne E) := by
  refine ⟨by decide,valid,Eval.equiv_uniformity.mp ?_⟩
  intro x C p
  rw [output,lower_same]
  exact same_simplest (h _ _ (p.1 0) (p.2.1 0) (p.2.2 0)) (bound _)

theorem admission (h : GuardedCut E) (bound : ∀ x, E x < cap x) :
    Generated (liftOne E) ∧ liftOne E = construct stock rule ∧
    Eval.Uniform (rule.eval stock (liftOne E)) (liftOne E) := by
  have a := accepted h bound
  exact ⟨.adj rule stock_generated a,((accepted_iff _ _ _).mp a).2.2⟩

end Dissertation.Phase2.Compounds.Exponential
