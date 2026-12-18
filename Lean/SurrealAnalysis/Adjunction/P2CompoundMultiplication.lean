import SurrealAnalysis.Adjunction.P2CompoundRing

/-! Exact multiplication terms and the three recursive calls. Each
affine representative has two slots. Single replacement calls preserve
the current value of the other coordinate. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.Phase2.Arithmetic
open scoped Dissertation.Phase2.Cuesta Classical

def mulTerm (b c : Bool) : Pol.{u} 2 :=
  let a := token (0,b)
  let d := token (1,c)
  line (.sub (.lit 0) (.mul a d)) ![d,a]

theorem mul_slots (b c : Bool) :
    (plain (mulTerm.{u} b c)).slots = {(0,b),(1,c)} := by
  ext j
  rw [mulTerm,line_slots]
  simp [Fin.exists_fin_two,Polynomial.slots,token,Generator.slots,oneArity]
  tauto

theorem mul_value (b c : Bool) (f : Op.{u} 2) (x : Inputs 2) (v : Supply 2) :
    (plain (mulTerm b c)).value ids f x v = corner (x 0) (x 1) (v (0,b)) (v (1,c)) := by
  rw [mulTerm,line_value,Fin.sum_univ_two]
  simp [Polynomial.value,token,Generator.value,ids,corner]
  rw [mul_comm (v (1,c)) (x 0)]
  abel

variable {C : Fin 2 → Sides.{u}} {x : Inputs.{u} 2}

theorem mul_iff (p : Eval.SetInput C x) (f : Op 2) (b c : Bool) (y : Surreal.{u}) :
    Values p f (mulTerm b c) y ↔ ∃ a d,
      a ∈ side (C 0) b ∧ d ∈ side (C 1) c ∧ corner (x 0) (x 1) a d = y := by
  unfold Values
  rw [mul_slots]
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,_,h (0,b) (.inl rfl),h (1,c) (.inr rfl),(mul_value _ _ _ _ _).symm⟩
  · rintro ⟨a,d,ha,hd,rfl⟩
    let v : Supply.{u} 2 := fun j => if j.1 = 0 then a else d
    refine ⟨v,?_,?_⟩
    · rintro _ (rfl|rfl)
      · exact ha
      · exact hd
    · exact mul_value b c f x v

def mulLeft (i : ULift.{u} Bool) := mulTerm.{u} i.down i.down
def mulRight (i : ULift.{u} Bool) := mulTerm.{u} i.down (!i.down)

theorem mul_options (p : Eval.SetInput C x) (f : Op 2) :
    Eval.output ((Rule.mk (options mulLeft) (options mulRight)).eval ids f) p =
    product (C 0) (C 1) (x 0) (x 1) := by
  unfold Eval.output Rule.eval product
  dsimp only
  congr 1
  · ext y
    rw [option_iff]
    constructor
    · rintro ⟨⟨b⟩,h⟩
      obtain ⟨a,d,ha,hd,e⟩ := (mul_iff p f b b y).mp h
      refine ⟨a,d,?_,e⟩
      cases b
      · exact Or.inl ⟨ha,hd⟩
      · exact Or.inr ⟨ha,hd⟩
    · rintro ⟨a,d,⟨ha,hd⟩|⟨ha,hd⟩,rfl⟩
      · exact ⟨⟨false⟩,(mul_iff p f false false _).mpr ⟨a,d,ha,hd,rfl⟩⟩
      · exact ⟨⟨true⟩,(mul_iff p f true true _).mpr ⟨a,d,ha,hd,rfl⟩⟩
  · ext y
    rw [option_iff]
    constructor
    · rintro ⟨⟨b⟩,h⟩
      obtain ⟨a,d,ha,hd,e⟩ := (mul_iff p f b (!b) y).mp h
      refine ⟨a,d,?_,e⟩
      cases b
      · exact Or.inl ⟨ha,hd⟩
      · exact Or.inr ⟨ha,hd⟩
    · rintro ⟨a,d,⟨ha,hd⟩|⟨ha,hd⟩,rfl⟩
      · exact ⟨⟨false⟩,(mul_iff p f false true _).mpr ⟨a,d,ha,hd,rfl⟩⟩
      · exact ⟨⟨true⟩,(mul_iff p f true false _).mpr ⟨a,d,ha,hd,rfl⟩⟩

theorem generated_mul : Generated (fun x : Inputs.{u} 2 => x 0 * x 1) := by
  apply generated_plain (l := mulLeft) (r := mulRight) (by decide)
  intro x C p
  rw [mul_options]
  exact product_uniform (p.1 0) (p.1 1)

def firstCall (b : Bool) : Pattern 2 := ⟨![some b,none],0,b,rfl⟩
def secondCall (c : Bool) : Pattern 2 := ⟨![none,some c],1,c,rfl⟩
def bothCall (b c : Bool) : Pattern 2 := ⟨![some b,some c],0,b,rfl⟩

def recursiveProduct (b c : Bool) : Co.{u} 2 :=
  .sub (.add (.gen (.call rfl (firstCall b))) (.gen (.call rfl (secondCall c))))
    (.gen (.call rfl (bothCall b c)))

def μ : Op.{u} 2 := fun x => x 0 * x 1

theorem recursive_value (b c : Bool) (x : Inputs.{u} 2) (v : Supply 2) :
    (recursiveProduct b c).value (Generator.value ids μ x v) =
    (plain (mulTerm b c)).value ids μ x v := by
  rw [mul_value]
  rfl

theorem recursive_slots (b c : Bool) :
    (recursiveProduct.{u} b c).slots Generator.slots = {(0,b),(1,c)} := by
  ext ⟨i,d⟩
  obtain ⟨i,h⟩ := i
  have q : i = 0 ∨ i = 1 := by omega
  rcases q with rfl|rfl <;>
    simp [recursiveProduct,Polynomial.slots,Generator.slots,Pattern.slots,
      firstCall,secondCall,bothCall] <;> aesop

theorem all_decrease (b c : Bool) (x : Inputs.{u} 2) (v : Supply 2)
    (a : Prior (v (0,b)) (x 0)) (d : Prior (v (1,c)) (x 1)) :
    mass ((firstCall b).tuple x v) < mass x ∧
    mass ((secondCall c).tuple x v) < mass x ∧
    mass ((bothCall b c).tuple x v) < mass x := by
  have e : ∀ j ∈ (recursiveProduct.{u} b c).slots Generator.slots,
      Prior (v j) (x j.1) := by
    rw [recursive_slots]
    rintro _ (rfl|rfl)
    · exact a
    · exact d
  exact ⟨Pattern.decreases _ _ _ (fun j h => e j (.inl (.inl h))),
    Pattern.decreases _ _ _ (fun j h => e j (.inl (.inr h))),
    Pattern.decreases _ _ _ (fun j h => e j (.inr h))⟩

end Dissertation.Phase2.Compounds.Syntax
