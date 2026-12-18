import SurrealAnalysis.Adjunction.P2CompoundAffine

/-! §3.1. The displayed representatives from the coefficient ring to
the option ring, evaluated term by term on arbitrary input cuts. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.Phase2.Arithmetic
open scoped Dissertation.Phase2.Cuesta Classical
variable {n : ℕ} {C : Fin n → Sides.{u}} {x : Inputs.{u} n}

def Values (_p : Eval.SetInput C x) (f : Op n) (t : Pol.{u} n) (y : Surreal.{u}) :=
  ∃ v, Allowed C (plain t).slots v ∧ (plain t).value ids f x v = y

theorem option_iff {p : Eval.SetInput C x} {f : Op n} {ι : Type u} {t : ι → Pol.{u} n}
    {y : Surreal.{u}} :
    y ∈ Eval.values ((options t).terms ids f) p ↔ ∃ i, Values p f (t i) y :=
  mem_iff

theorem slot_iff {t : Pol.{u} n} {j : Slot n} {p : Eval.SetInput C x}
    {f : Op n} {h : Surreal → Surreal} {y : Surreal}
    (slots : (plain t).slots = {j})
    (val : ∀ v, (plain t).value ids f x v = h (v j)) :
    Values p f t y ↔ y ∈ h '' side (C j.1) j.2 := by
  unfold Values
  rw [slots]
  constructor
  · rintro ⟨v,u,rfl⟩
    exact ⟨_,u j rfl,(val v).symm⟩
  · rintro ⟨a,z,rfl⟩
    exact ⟨fun _ => a,by rintro _ rfl; exact z,val _⟩

def oppositeTerm (b : Bool) : Pol.{u} 1 :=
  line (.sub (.lit 0) (token (0,b))) (fun _ => .lit 0)

theorem opposite_slots (b : Bool) : (plain (oppositeTerm.{u} b)).slots = {(0,b)} := by
  ext j
  rw [oppositeTerm,line_slots]
  simp [Polynomial.slots,token,Generator.slots,oneArity]

theorem opposite_options {C : Fin 1 → Sides.{u}} {x : Inputs.{u} 1}
    (p : Eval.SetInput C x) (b : Bool) (f : Op 1) :
    Eval.values ((options (fun _ : ULift.{u} Unit => oppositeTerm b)).terms ids f) p =
    Neg.neg '' side (C 0) b := by
  ext y
  rw [option_iff]
  have e : Values p f (oppositeTerm b) y ↔ y ∈ Neg.neg '' side (C 0) b := by
    apply slot_iff (j := (0,b)) (h := Neg.neg) (opposite_slots b)
    intro v
    rw [oppositeTerm,line_value]
    simp [Polynomial.value,token,Generator.value,ids]
  exact ⟨fun ⟨_,h⟩ => e.mp h,fun h => ⟨⟨()⟩,e.mpr h⟩⟩

theorem generated_neg : Generated (fun x : Inputs.{u} 1 => -(x 0)) := by
  apply generated_plain
    (l := fun _ : ULift.{u} Unit => oppositeTerm true)
    (r := fun _ : ULift.{u} Unit => oppositeTerm false) (by decide)
  intro x C p
  unfold Eval.output Rule.eval
  dsimp only
  rw [opposite_options,opposite_options]
  exact neg_uniform (p.1 0)

def addTerm (b : Bool) : ULift.{u} Bool → Pol.{u} 2
  | ⟨false⟩ => line (token (0,b)) ![.lit 0,.lit 1]
  | ⟨true⟩ => line (token (1,b)) ![.lit 1,.lit 0]

theorem add_slots (b : Bool) (i : ULift.{u} Bool) :
    (plain (addTerm b i)).slots = {(if i.down then 1 else 0,b)} := by
  ext j
  rcases i with ⟨_|_⟩ <;>
    rw [addTerm,line_slots,token_slots] <;> simp [Fin.exists_fin_two,Polynomial.slots]

theorem add_options {C : Fin 2 → Sides.{u}} {x : Inputs.{u} 2}
    (p : Eval.SetInput C x) (b : Bool) (f : Op 2) :
    Eval.values ((options (addTerm b)).terms ids f) p =
    (· + x 1) '' side (C 0) b ∪ (x 0 + ·) '' side (C 1) b := by
  ext y
  rw [option_iff]
  have l : Values p f (addTerm b ⟨false⟩) y ↔ y ∈ (· + x 1) '' side (C 0) b := by
    apply slot_iff (j := (0,b)) (h := (· + x 1)) (add_slots b ⟨false⟩)
    intro v
    rw [addTerm,line_value,Fin.sum_univ_two]
    simp [Polynomial.value,token,Generator.value,ids]
  have r : Values p f (addTerm b ⟨true⟩) y ↔ y ∈ (x 0 + ·) '' side (C 1) b := by
    apply slot_iff (j := (1,b)) (h := (x 0 + ·)) (add_slots b ⟨true⟩)
    intro v
    rw [addTerm,line_value,Fin.sum_univ_two]
    simp [Polynomial.value,token,Generator.value,ids,add_comm]
  constructor
  · rintro ⟨⟨_|_⟩,h⟩
    · exact Or.inl (l.mp h)
    · exact Or.inr (r.mp h)
  · rintro (h|h)
    · exact ⟨⟨false⟩,l.mpr h⟩
    · exact ⟨⟨true⟩,r.mpr h⟩

theorem generated_add : Generated (fun x : Inputs.{u} 2 => x 0 + x 1) := by
  apply generated_plain (l := addTerm false) (r := addTerm true) (by decide)
  intro x C p
  unfold Eval.output Rule.eval
  dsimp only
  rw [add_options,add_options]
  exact sum_uniform (p.1 0) (p.1 1)

end Dissertation.Phase2.Compounds.Syntax
