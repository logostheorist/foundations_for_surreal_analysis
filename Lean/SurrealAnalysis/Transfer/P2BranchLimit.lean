import SurrealAnalysis.Transfer.P2WitnessDelay
import Mathlib.Tactic.Linarith

/-! B219. A continuous, pointwise ordered family of Left options for
the delayed witness J. The threshold is absent from its coefficients. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Branch
open Dissertation.SurdReview Dissertation.B060 Dissertation.Selectors
open Dissertation.Phase2.Compounds.Syntax Dissertation.Phase2.Witness.Delay
open Ordinal
open scoped Classical Dissertation.Phase2.Cuesta
local notation "ι" => Ordinal.toSurreal

def option (a : Ordinal.{u}) (x : Surreal.{u}) := min 0 (ι a - x)

theorem ordered_options {a b : Ordinal.{u}} (h : a ≤ b) (x : Surreal.{u}) :
    option a x ≤ option b x :=
  min_le_min_left _ (sub_le_sub_right (toSurreal.monotone h) _)

theorem continuous_options (a : Ordinal.{u}) (ε : Surreal.{u}) (he : 0 < ε)
    (x y : Surreal.{u}) (h : |x-y| < ε) : |option a x - option a y| < ε := by
  obtain ⟨l,r⟩ := abs_lt.mp h
  unfold option
  rw [abs_lt,min_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem successful (a : Ordinal.{u}) (x : Surreal.{u}) :
    0 ≤ option a x ↔ x ≤ ι a := by simp [option,sub_nonneg]

theorem tail_test (a b : Ordinal.{u}) : 0 ≤ option a (ι b) ↔ b ≤ a := by
  rw [successful,toSurreal.le_iff_le]

theorem first_failure :
    (∀ x : Surreal.{u}, length x < eps 0 → J (eps 0) x = 1) ∧
    length (ι (eps (0 : Ordinal.{u}))) < eps 1 ∧ J (eps 0) (ι (eps (0 : Ordinal.{u}))) = 0 ∧
    (∀ a < eps (0 : Ordinal.{u}), option a (ι (eps 0)) < 0) := by
  refine ⟨fun x h => ?_,by rw [length_ordinal]; exact eps_zero_lt_eps_one,
    by rw [J,at_boundary,_root_.sub_self],fun a ha => lt_of_not_ge ((tail_test a _).not.mpr ha.not_le)⟩
  rw [J,off (eps_limit 0) h,_root_.sub_zero]

def bounds (E : Ordinal.{u}) (x : Surreal.{u}) : Sides :=
  ⟨{z | ∃ a < E, z = option a x},∅⟩

theorem uniform {E : Ordinal.{u}} (l : IsLimit E) (x : Surreal.{u}) :
    Presents (bounds E x) (J E x) := by
  unfold J D
  by_cases h : outside E x
  · rw [if_pos h,_root_.sub_self]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,fun _ _ => ?_⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact lt_of_not_ge fun g => (toSurreal.strictMono (Order.lt_succ a)).not_le
        ((h _ (l.succ_lt ha)).trans ((successful a x).mp g))
    · rw [length_zero]
      exact Ordinal.zero_le _
  · rw [if_neg h,_root_.sub_zero]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,?_⟩
    · rintro _ ⟨a,_,rfl⟩
      exact (min_le_left _ _).trans_lt zero_lt_one
    intro y hy
    unfold outside at h
    push_neg at h
    obtain ⟨a,ha,t⟩ := h
    have pos := ((successful a x).mpr t.le).trans_lt (hy.1 _ ⟨a,ha,rfl⟩)
    rw [← emb_unit,length_ordinal,← Ordinal.succ_zero]
    apply Order.succ_le_iff.mpr
    apply toSurreal.lt_iff_lt.mp
    rw [Dissertation.B049.emb_zero]
    exact pos.trans_le (le_length y)

def clip : Genetic.Op.{u} 1 := fun x => min 0 (x 0)

theorem generated_clip : Generated clip.{u} := by
  have iden : Generated (fun x : Inputs.{u} 1 => x 0) := .coord _
  have eq : clip.{u} = fun x : Inputs 1 => x 0 - x 0 * U x := by
    funext x
    rcases lt_or_ge (x 0) 0 with h|h
    · simp [clip,U,step,h,min_eq_right h.le]
    · simp [clip,U,step,not_lt.mpr h,min_eq_left h]
  rw [eq]
  exact iden.sub (iden.mul generated_step)

def clips : ∀ i, Genetic.Op.{u} (oneArity i) := fun _ => clip
def clause (E : Ordinal.{u}) (i : E.toType) : Pol.{u} 1 :=
  gate 0 (-1) (ι (typein (α := E.toType) (· < ·) i))

theorem unused (E : Ordinal.{u}) (i : E.toType) : (plain (clause E i)).slots = ∅ := by
  ext j
  simp [clause,plain,Fraction.slots,Polynomial.slots,gate,Affine.slots]

theorem value (E : Ordinal.{u}) (i : E.toType) (f : Genetic.Op.{u} 1)
    (x : Inputs 1) (v : Supply 1) : (plain (clause E i)).value clips f x v =
    option (typein (α := E.toType) (· < ·) i) (x 0) := by
  simp [plain,clause,Fraction.value,Fraction.den,Polynomial.value,gate,Affine.value,
    clips,clip,option,sub_eq_add_neg,add_comm]

theorem evaluation {x : Inputs.{u} 1} {C : Fin 1 → Sides} (p : Compounds.Eval.SetInput C x)
    (E : Ordinal.{u}) (f : Genetic.Op.{u} 1) :
    Compounds.Eval.output ((Rule.mk (options (clause E)) (emptyFamily 1)).eval clips f) p =
      bounds E (x 0) := by
  unfold Compounds.Eval.output Rule.eval
  dsimp only
  rw [empty_values,slot_free p (fun i => unused E i) _ (fun i v => value E i f x v)]
  unfold bounds
  congr 1
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,typein_lt_self i,rfl⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨i,e⟩ := typein_surj (α := E.toType) (· < ·)
      (show a < type (α := E.toType) (· < ·) by rw [type_toType]; exact h)
    exact ⟨i,by simp only [e]⟩

theorem generated_continuous_options {E : Ordinal.{u}} (l : IsLimit E) :
    Generated (fun x : Inputs 1 => J E (x 0)) := by
  refine .adj (ar := oneArity) (G := clips) ⟨options (clause E),emptyFamily _⟩
    (fun _ => generated_clip) ⟨by decide,⟨?_,fun i => PEmpty.elim i⟩,
      Compounds.Eval.equiv_uniformity.mp ?_⟩
  · intro _ _ _ _ _
    exact zero_lt_one
  · intro x C p
    rw [evaluation]
    exact uniform l _

end Dissertation.Phase2.Branch
