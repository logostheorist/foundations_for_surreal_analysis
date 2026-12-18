import SurrealAnalysis.Transfer.P2WitnessDelay

/-! Addendum 10, Proposition M. Every gate, including the one at
the limit height, is a single adjunction over earlier symbols. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Delay
open Dissertation.SurdReview Dissertation.B060
open Dissertation.Phase2.Compounds.Syntax
open Ordinal
open scoped Classical Dissertation.Phase2.Cuesta
local notation "ι" => Ordinal.toSurreal
local notation "E" => eps 0
local notation "H" => phi omega0 0

def g (b : Ordinal.{u}) (x : Surreal.{u}) : Surreal.{u} := if outside E x then ι b else 0
def left (a : Ordinal.{u}) (x : Surreal.{u}) : Surreal.{u} := g a x + D E x - 1

theorem product (b : Ordinal.{u}) (x : Surreal.{u}) : g b x = ι b * D E x := by
  by_cases h : outside E x <;> simp [g,D,h]

theorem left_eq (a : Ordinal.{u}) (x : Surreal.{u}) :
    left a x = if outside E x then ι a else -1 := by
  by_cases h : outside E x <;> simp [left,g,D,h]

theorem gate_uniform (b : Ordinal.{u}) (x : Surreal.{u}) :
    Presents ⟨{z | ∃ a < b, z = left a x},∅⟩ (g b x) := by
  unfold g
  by_cases h : outside E x
  · rw [if_pos h]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,?_⟩
    · rintro _ ⟨a,l,rfl⟩
      rw [left_eq,if_pos h]
      exact toSurreal.strictMono l
    intro y hy
    rw [length_ordinal]
    by_contra! l
    have u := hy.1 _ ⟨_,l,rfl⟩
    rw [left_eq,if_pos h] at u
    exact u.not_le (le_length y)
  · rw [if_neg h]
    refine ⟨⟨?_,fun _ e => False.elim e⟩,fun _ _ => ?_⟩
    · rintro _ ⟨a,_,rfl⟩
      rw [left_eq,if_neg h]
      exact neg_lt_zero.mpr zero_lt_one
    · rw [length_zero]
      exact Ordinal.zero_le _

def below (b : Ordinal.{u}) (i : b.toType) := typein (α := b.toType) (· < ·) i

abbrev arity (b : Ordinal.{u}) (_ : Option b.toType) : ℕ := 1

def earlier (b : Ordinal.{u}) : ∀ i, Genetic.Op (arity b i)
  | none => fun x => D E (x 0)
  | some i => fun x => g (below b i) (x 0)

def read (b : Ordinal.{u}) (i : Option b.toType) : Poly 1 (arity b) true :=
  .gen ⟨i,.lit 0,.lit 1,fun _ _ => .lit 1,fun _ => .lit 0⟩

def clause (b : Ordinal.{u}) (i : b.toType) : Fraction 1 (arity b) :=
  ⟨.sub (.add (read b (some i)) (read b none)) (.lit 1),.lit 1⟩

def rule (b : Ordinal.{u}) : Rule 1 (arity b) :=
  ⟨⟨b.toType,clause b⟩,⟨PEmpty,fun i => nomatch i⟩⟩

theorem no_slots (b : Ordinal.{u}) (i : b.toType) : (clause b i).slots = ∅ := by
  ext j
  simp [clause,Fraction.slots,Polynomial.slots,read,Affine.slots]

theorem clause_value (b : Ordinal.{u}) (i : b.toType) (f : Genetic.Op 1)
    (x : Inputs 1) (v : Supply 1) :
    (clause b i).value (earlier b) f x v = left (below b i) (x 0) := by
  simp [clause,Fraction.value,Fraction.den,Polynomial.value,read,Affine.value,earlier,left]

theorem output_eq (b : Ordinal.{u}) (f : Genetic.Op 1) {x : Inputs 1}
    {C : Fin 1 → Sides} (p : Compounds.Eval.SetInput C x) :
    Compounds.Eval.output ((rule b).eval (earlier b) f) p =
      ⟨{z | ∃ a < b, z = left a (x 0)},∅⟩ := by
  unfold Compounds.Eval.output Rule.eval
  dsimp only
  rw [slot_free p (fun i => no_slots b i) _ (fun i v => clause_value b i f x v)]
  congr 1
  · ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,typein_lt_self i,rfl⟩
    · rintro ⟨a,l,rfl⟩
      obtain ⟨i,e⟩ := typein_surj (α := b.toType) (· < ·)
        (show a < type (α := b.toType) (· < ·) by rw [type_toType]; exact l)
      exact ⟨i,by rw [← e]; rfl⟩
  · ext y
    rw [mem_iff]
    exact ⟨fun ⟨i,_⟩ => PEmpty.elim i,fun e => False.elim e⟩

theorem generated_g (b : Ordinal.{u}) :
    Generated (fun x : Inputs 1 => g b (x 0)) := by
  induction b using Ordinal.induction with
  | h b ih =>
    refine .adj (ar := arity b) (G := earlier b) (rule b) ?_
      ⟨by decide,⟨fun _ _ _ _ _ => zero_lt_one,fun i => PEmpty.elim i⟩,
        Compounds.Eval.equiv_uniformity.mp ?_⟩
    · rintro (_|i)
      · exact generated_D _
      · exact ih _ (typein_lt_self i)
    · intro x C p
      rw [output_eq]
      exact gate_uniform _ _

theorem terminal : g H = LimitTest.g.{u} := rfl

theorem retest : phi omega0 (0 : Ordinal.{u}) < phi omega0 H :=
  (phi_normal _).strictMono (phi_pos omega0_pos _)

end Dissertation.Phase2.Witness.Delay
