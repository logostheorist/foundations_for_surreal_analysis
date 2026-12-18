import SurrealAnalysis.Adjunction.P2CompoundRing
import SurrealAnalysis.Ordinals.P2CuestaOmega

/-! The exact Omega presentation in §3.1 uses positive integer indices.
The reference uniformity theorem includes index zero, a redundant option
on each side. The independent Left zero term is retained. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.Phase2.Cuesta
open scoped Dissertation.Phase2.Cuesta
variable {C : Fin 1 → Sides.{u}} {x : Inputs.{u} 1}

def Ω : Genetic.Op.{u} 1 := fun x => omegaMap (x 0)
def unary (b : Bool) : Pattern 1 := ⟨fun _ => some b,0,b,rfl⟩

def scaled (b : Bool) (q : Surreal.{u}) : Pol 1 :=
  .gen ⟨⟨()⟩,.mul (.lit q) (.gen (.call rfl (unary b))),.lit 0,
    fun _ _ => .lit 0,fun _ => .lit 0⟩

theorem scaled_slots (b : Bool) (q : Surreal.{u}) :
    (plain (scaled b q)).slots = {(0,b)} := by
  ext ⟨i,d⟩
  rw [Subsingleton.elim i 0]
  simp [plain,Fraction.slots,scaled,Polynomial.slots,Affine.slots,Generator.slots,
    Pattern.slots,unary,eq_comm]

theorem scaled_iff (b : Bool) (q : Surreal.{u}) (p : Eval.SetInput C x) (y : Surreal) :
    Values p Ω (scaled b q) y ↔ y ∈ (fun a => omegaMap a * q) '' side (C 0) b := by
  apply slot_iff (j := (0,b)) (h := fun a => omegaMap a * q) (scaled_slots b q)
  intro v
  rw [plain_value]
  simp [scaled,Polynomial.value,Affine.value,Generator.value,unary,Ω,Pattern.tuple,mul_comm]

theorem literal_iff {n : ℕ} {C : Fin n → Sides.{u}} {x : Inputs n}
    (p : Eval.SetInput C x) (f : Genetic.Op n) (c y : Surreal.{u}) :
    Values p f (.lit c) y ↔ c = y := by
  constructor
  · rintro ⟨v,_,rfl⟩
    rw [plain_value]
    rfl
  · rintro rfl
    refine ⟨fun _ => 0,?_,?_⟩
    · simp [Allowed,plain,Fraction.slots,Polynomial.slots]
    · rw [plain_value]
      rfl

def omegaLeft : Option (ULift.{u} ℕ) → Pol.{u} 1
  | none => .lit 0
  | some n => scaled false (n.down+1 : ℕ)

def omegaRight (n : ULift.{u} ℕ) : Pol.{u} 1 := scaled true (1/2^(n.down+1))

def omegaPositive (A : Sides.{u}) : Sides.{u} :=
  ⟨insert 0 {p | ∃ z ∈ A.L, ∃ n : ℕ, omegaMap z * (n+1 : ℕ) = p},
    {p | ∃ z ∈ A.R, ∃ n : ℕ, omegaMap z / 2^(n+1) = p}⟩

theorem omega_options (p : Eval.SetInput C x) :
    Eval.output ((Rule.mk (options omegaLeft) (options omegaRight)).eval ids Ω) p =
    omegaPositive (C 0) := by
  unfold Eval.output Rule.eval omegaPositive
  dsimp only
  congr 1
  · ext y
    rw [option_iff]
    constructor
    · rintro ⟨_|⟨⟨n⟩⟩,h⟩
      · exact .inl ((literal_iff p Ω 0 y).mp h).symm
      · obtain ⟨a,e,l⟩ := (scaled_iff false ((n+1 : ℕ) : Surreal) p y).mp h
        exact .inr ⟨a,e,n,l⟩
    · rintro (rfl|⟨a,e,n,rfl⟩)
      · exact ⟨none,(literal_iff p Ω 0 _).mpr rfl⟩
      · exact ⟨some ⟨n⟩,(scaled_iff false _ p _).mpr ⟨a,e,rfl⟩⟩
  · ext y
    rw [option_iff]
    constructor
    · rintro ⟨⟨n⟩,h⟩
      obtain ⟨a,e,l⟩ := (scaled_iff true (1/2^(n+1)) p y).mp h
      exact ⟨a,e,n,by simpa only [one_mul,div_eq_mul_inv] using l⟩
    · rintro ⟨a,e,n,rfl⟩
      exact ⟨⟨n⟩,(scaled_iff true (1/2^(n+1)) p _).mpr
        ⟨a,e,by rw [one_div,div_eq_mul_inv]⟩⟩

theorem positive_uniform {A : Sides.{u}} {z : Surreal} (h : Presents A z) :
    Presents (omegaPositive A) (omegaMap z) := by
  apply cofinal_value (omega_uniform h)
  · constructor
    · rintro _ (rfl|⟨a,e,_|n,rfl⟩)
      · exact ⟨0,.inl rfl,le_rfl⟩
      · exact ⟨0,.inl rfl,by simp⟩
      · exact ⟨_,.inr ⟨a,e,n,rfl⟩,le_rfl⟩
    · rintro _ ⟨a,e,_|n,rfl⟩
      · exact ⟨_,⟨a,e,0,rfl⟩,by simpa using (half_lt_self (omega_pos a)).le⟩
      · exact ⟨_,⟨a,e,n,rfl⟩,le_rfl⟩
  · constructor
    · rintro _ (rfl|⟨a,e,n,rfl⟩)
      · exact omega_pos z
      · exact omega_multiple_lt (h.1.1 _ e) _
    · rintro _ ⟨a,e,n,rfl⟩
      exact omega_div_lt (h.1.2 _ e) _

theorem generated_omega : Generated Ω.{u} := by
  apply generated_plain (l := omegaLeft) (r := omegaRight) (by decide)
  intro x C p
  rw [omega_options]
  exact positive_uniform (p.1 0)

end Dissertation.Phase2.Compounds.Syntax
