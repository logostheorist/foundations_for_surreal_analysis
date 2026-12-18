import SurrealAnalysis.Adjunction.P2CompoundRecursion
import SurrealAnalysis.Fields.P2Arithmetic

/-! Affine representatives with identity as the only earlier operation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open scoped Dissertation.Phase2.Cuesta Classical
variable {n : ℕ} {C : Fin n → Sides.{u}} {x : Inputs.{u} n}

def side (A : Sides.{u}) : Bool → Set Surreal.{u}
  | false => A.L
  | true => A.R

def Allowed (C : Fin n → Sides.{u}) (s : Set (Slot n)) (v : Supply n) :=
  ∀ j ∈ s, v j ∈ side (C j.1) j.2

theorem allowed {s : Set (Slot n)} (a : Args C s) : Allowed C s (supply a) := by
  rintro ⟨i,_|_⟩ h
  · rw [supply,dif_pos h]
    exact (a.1 ⟨i,h⟩).property
  · rw [supply,dif_pos h]
    exact (a.2 ⟨i,h⟩).property

theorem realize {s : Set (Slot n)} {v : Supply n} (h : Allowed C s v) :
    ∃ a : Args C s, ∀ j ∈ s, supply a j = v j := by
  refine ⟨⟨fun i => ⟨_,h (i.val,false) i.property⟩,
    fun i => ⟨_,h (i.val,true) i.property⟩⟩,?_⟩
  rintro ⟨i,_|_⟩ e <;> rw [supply,dif_pos e]

theorem mem_iff {I : Type u} {ar : I → ℕ} {G : ∀ i, Op.{u} (ar i)} {f : Op n}
    {T : Family n ar} {p : Eval.SetInput C x} {y : Surreal.{u}} :
    y ∈ Eval.values (T.terms G f) p ↔
    ∃ i v, Allowed C (T.term i).slots v ∧ (T.term i).value G f x v = y := by
  rw [Eval.mem_values]
  constructor
  · rintro ⟨i,a,rfl⟩
    exact ⟨i,supply a,allowed a,rfl⟩
  · rintro ⟨i,v,h,rfl⟩
    obtain ⟨a,e⟩ := realize h
    exact ⟨i,a,(T.term i).agree ⟨e,fun _ _ => rfl⟩⟩

def oneArity : ULift.{u} Unit → ℕ := fun _ => 1

def ids : ∀ i, Op.{u} (oneArity i) := fun _ x => x (0 : Fin 1)

abbrev Co (n : ℕ) := Coeff n oneArity.{u} true
abbrev Pol (n : ℕ) := Poly n oneArity.{u} true
abbrev Frac (n : ℕ) := Fraction n oneArity.{u}

def token (j : Slot n) : Co.{u} n :=
  .gen (.earlier ⟨()⟩ fun _ => j)

theorem token_slots (j : Slot n) : (token.{u} j).slots Generator.slots = {j} := by
  ext a
  change (∃ _ : Fin 1, j = a) ↔ a = j
  exact ⟨fun ⟨_,e⟩ => e.symm,fun e => ⟨0,e.symm⟩⟩

def plain (p : Pol.{u} n) : Frac n := ⟨p,.lit 1⟩

theorem plain_positive (p : Pol.{u} n) : (plain p).Positive ids := by
  intro _ _ _ _
  exact zero_lt_one

theorem plain_value (p : Pol.{u} n) (f : Op n) (x : Inputs n) (v : Supply n) :
    (plain p).value ids f x v = p.value (Affine.value ids f x v) := by
  change _ / (1 : Surreal.{u}) = _
  rw [div_one]
  rfl

def line (c : Co.{u} n) (a : Fin n → Co.{u} n) : Pol n :=
  .gen ⟨⟨()⟩,c,.lit 1,fun _ => a,fun _ => .lit 0⟩

theorem line_slots (c : Co.{u} n) (a : Fin n → Co.{u} n) (j : Slot n) :
    j ∈ (plain (line c a)).slots ↔ j ∈ c.slots Generator.slots ∨
      ∃ i, j ∈ (a i).slots Generator.slots := by
  simp [plain,Fraction.slots,line,Polynomial.slots,Affine.slots,oneArity]

theorem line_value (c : Co.{u} n) (a : Fin n → Co.{u} n) (f : Op n) (x : Inputs n)
    (v : Supply n) :
    (plain (line c a)).value ids f x v =
    c.value (Generator.value ids f x v) + ∑ j, (a j).value (Generator.value ids f x v) * x j := by
  rw [plain_value]
  simp only [line,Polynomial.value,Affine.value,ids,add_zero,one_mul]

def options {ι : Type u} (p : ι → Pol.{u} n) : Family n oneArity :=
  ⟨ι,fun i => plain (p i)⟩

theorem generated_plain {ι κ : Type u} {l : ι → Pol.{u} n} {r : κ → Pol.{u} n}
    {f : Op.{u} n} (hn : 0 < n)
    (h : ∀ x C (p : Eval.SetInput C x),
      Presents (Eval.output ((Rule.mk (options l) (options r)).eval ids f) p) (f x)) :
    Generated f :=
  .adj (G := ids) (ar := oneArity) ⟨options l,options r⟩
    (fun _ => .coord (0 : Fin 1)) ⟨hn,⟨fun _ => plain_positive _,fun _ => plain_positive _⟩,
      Eval.equiv_uniformity.mp h⟩

end Dissertation.Phase2.Compounds.Syntax
