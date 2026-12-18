import SurrealAnalysis.Witnesses.P2WitnessStructures
import SurrealAnalysis.Compounds.P2CompoundExactGrid
import SurrealAnalysis.RecursiveBounds.SharpApplication

/-! Addendum 10. A slot-free delayed witness at every epsilon height.
The threshold itself is absent from the coefficients. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Delay
open Dissertation.SurdReview Dissertation.B060 Dissertation.Selectors
open Dissertation.Phase2.Compounds.Syntax
open Ordinal
open scoped Classical Dissertation.Phase2.Cuesta
local notation "ι" => Ordinal.toSurreal

def outside (E : Ordinal.{u}) (x : Surreal.{u}) := ∀ a < E, ι a ≤ x
def D (E : Ordinal.{u}) (x : Surreal.{u}) : Surreal.{u} := if outside E x then 1 else 0
def J (E : Ordinal.{u}) (x : Surreal.{u}) : Surreal.{u} := 1 - D E x

theorem flag_eq : D (eps.{u} 0) = LimitTest.flag := by
  funext x
  unfold D LimitTest.flag
  rw [emb_unit]
  rfl

theorem at_boundary (E : Ordinal.{u}) : D E (ι E) = 1 :=
  if_pos (fun _ l => toSurreal.monotone l.le)

theorem off {E : Ordinal.{u}} (l : IsLimit E) {x : Surreal.{u}} (h : length x < E) :
    D E x = 0 := by
  apply if_neg
  intro u
  exact (Order.lt_succ _).not_le (toSurreal.le_iff_le.mp
    ((u _ (l.succ_lt h)).trans (le_length x)))

theorem eps_limit (γ : Ordinal.{u}) : IsLimit (eps γ) := by
  rw [← eps_omega_fixed]
  exact isLimit_opow_left isLimit_omega0 (phi_pos zero_lt_one γ).ne'

def cuts (E : Ordinal.{u}) (x : Surreal.{u}) : Sides :=
  ⟨{z | ∃ ξ < E, z = -step (x-ι ξ)},∅⟩

theorem threshold (x : Surreal.{u}) (ξ : Ordinal.{u}) :
    -step (x-ι ξ) = if ι ξ ≤ x then -1 else 0 := by
  rcases le_or_gt (ι ξ) x with h|h
  · simp [step,h,not_lt.mpr (sub_nonneg.mpr h)]
  · simp [step,h.not_le,sub_neg.mpr h]

theorem J_uniform (E : Ordinal.{u}) (x : Surreal.{u}) : Presents (cuts E x) (J E x) := by
  unfold J D
  by_cases h : outside E x
  · rw [if_pos h,_root_.sub_self]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,fun _ _ => ?_⟩
    · rintro _ ⟨ξ,l,rfl⟩
      rw [threshold,if_pos (h _ l)]
      exact neg_lt_zero.mpr zero_lt_one
    · rw [length_zero]
      exact Ordinal.zero_le _
  · rw [if_neg h,_root_.sub_zero]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,?_⟩
    · rintro _ ⟨ξ,_,rfl⟩
      rw [threshold]
      split
      · exact (neg_lt_zero.mpr zero_lt_one).trans zero_lt_one
      · exact zero_lt_one
    intro y hy
    unfold outside at h
    push_neg at h
    obtain ⟨ξ,l,p⟩ := h
    have a := hy.1 _ ⟨ξ,l,rfl⟩
    rw [threshold,if_neg p.not_le] at a
    rw [← emb_unit,length_ordinal,← Ordinal.succ_zero]
    apply Order.succ_le_iff.mpr
    apply toSurreal.lt_iff_lt.mp
    rw [Dissertation.B049.emb_zero]
    exact a.trans_le (le_length y)

def term (E : Ordinal.{u}) (i : E.toType) : Pol.{u} 1 :=
  .sub (.lit 0) (gate 0 1 (-ι (typein (α := E.toType) (· < ·) i)))

theorem term_slots (E : Ordinal.{u}) (i : E.toType) :
    (plain (term E i)).slots = ∅ := by
  ext j
  simp [term,plain,Fraction.slots,Polynomial.slots,gate,Affine.slots]

theorem term_value (E : Ordinal.{u}) (i : E.toType) (f : Genetic.Op.{u} 1)
    (x : Inputs 1) (v : Supply 1) : (plain (term E i)).value units f x v =
    -step (x 0 - ι (typein (α := E.toType) (· < ·) i)) := by
  change (0 - (gate (0 : Fin 1) 1 (-ι (typein (α := E.toType) (· < ·) i))).value
    (Affine.value units f x v)) / 1 = _
  rw [_root_.div_one,_root_.zero_sub,gate_value,_root_.one_mul,sub_eq_add_neg]

theorem evaluated {x : Inputs.{u} 1} {C : Fin 1 → Sides} (p : Compounds.Eval.SetInput C x)
    (E : Ordinal.{u}) (f : Genetic.Op.{u} 1) :
    Compounds.Eval.output ((Rule.mk (options (term E)) (emptyFamily 1)).eval units f) p =
      cuts E (x 0) := by
  unfold Compounds.Eval.output Rule.eval
  dsimp only
  rw [empty_values,slot_free p (fun i => term_slots E i) _ (fun i v => term_value E i f x v)]
  unfold cuts
  congr 1
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,typein_lt_self i,rfl⟩
  · rintro ⟨ξ,h,rfl⟩
    obtain ⟨i,e⟩ := typein_surj (α := E.toType) (· < ·)
      (show ξ < type (α := E.toType) (· < ·) by rw [type_toType]; exact h)
    exact ⟨i,by simp only [e]⟩

theorem generated_J (E : Ordinal.{u}) :
    Generated (fun x : Inputs 1 => J E (x 0)) := by
  refine .adj (ar := oneArity) (G := units) ⟨options (term E),emptyFamily _⟩
    (fun _ => generated_step) ⟨by decide,⟨?_,fun i => PEmpty.elim i⟩,
      Compounds.Eval.equiv_uniformity.mp ?_⟩
  · intro _ _ _ _ _
    exact zero_lt_one
  · intro x C p
    rw [evaluated]
    exact J_uniform E _

theorem generated_D (E : Ordinal.{u}) :
    Generated (fun x : Inputs 1 => D E (x 0)) := by
  simpa only [J,sub_sub_cancel] using (Generated.literal 1).sub (generated_J E)

theorem output (E γ : Ordinal.{u}) (x : Surreal.{u}) : length (D E x) < eps γ := by
  unfold D
  split
  · rw [← emb_unit,length_ordinal]
    exact one_lt_phi zero_lt_one _
  · rw [length_zero]
    exact phi_pos zero_lt_one _

theorem ranks (E : Ordinal.{u}) : VR (D E) = 0 ∧ BVR (D E) = 0 := by
  have h : BVR (D E) ≤ 0 :=
    (uniform_iff _ 0).mpr fun γ x _ => by simpa only [zero_add] using output E γ x
  exact ⟨((bridge _).1.trans h).antisymm bot_le,h.antisymm bot_le⟩

theorem least_witness {E U : Ordinal.{u}} (l : IsLimit E) (h : E < U) :
    IsLeast {a | ∃ y : Tree U, D E y.val = 1 ∧ birthday y = a} E := by
  refine ⟨⟨⟨ι E,by rwa [length_ordinal]⟩,at_boundary _,length_ordinal _⟩,?_⟩
  rintro _ ⟨y,k,rfl⟩
  exact le_of_not_gt fun w => zero_ne_one ((off l w).symm.trans k)

end Dissertation.Phase2.Witness.Delay
