import SurrealAnalysis.Inverses.P2SignPermutation
import SurrealAnalysis.BirthdayFields.P2SignSubfields
import SurrealAnalysis.Transfer.P2WitnessGate

/-! Proposition X (B191). The value is the B092 permutation. The chosen
presentation uses only short coefficients, even in the gate at ε₀. -/
noncomputable section
universe u
namespace Dissertation.Inverse
open Ordinal Dissertation.B060 Dissertation.SurdReview
open scoped Classical Dissertation.Phase2.Cuesta
theorem translated_high (n : ℕ) : high.{u} n = E + low n := by
  induction n with
  | zero => rw [low_zero,add_zero]; rfl
  | succ n ih => rw [high_next,ih,low_next,add_assoc]

open Dissertation.Phase2.Witness
local notation "flagX" => Delay.D (eps 0)
local notation "gateX" => Delay.g (eps 0)
local notation "delayed" => Delay.outside (eps 0)
theorem high_ok (n : ℕ) : delayed (high.{u} n) :=
  fun _ h => toSurreal.monotone (h.le.trans (Ordinal.le_add_right _ _))

def newForward (x : Surreal.{u}) :=
  x + mark low x - gateX x * point 0 (x-gateX x) - flagX x * mark low (x-gateX x-1)

theorem reuse (x : Surreal.{u}) : newForward x = forward x := by
  unfold newForward forward
  by_cases h : delayed x
  · have eq : gateX x = E := by rw [Delay.g,if_pos h,E,high,Nat.cast_zero,add_zero]
    have a : point 0 (x-E) = point E x := by
      unfold point mark hit
      simp [Set.mem_range, sub_eq_zero, eq_comm]
    have b : mark low (x-E-1) = mark (next high) x := by
      unfold mark hit
      congr 1
      apply propext
      apply exists_congr
      intro i
      change low i.down = x - E - 1 ↔ high (i.down+1) = x
      rw [high_next,translated_high]
      constructor <;> intro e <;> linarith
    rw [eq,a,b,Delay.D,if_pos h,one_mul]
  · have a : point E x = 0 := by
      apply if_neg
      rintro ⟨i,rfl⟩
      exact h (high_ok 0)
    have b : mark (next high) x = 0 := by
      apply if_neg
      rintro ⟨i,rfl⟩
      exact h (high_ok (i.down+1))
    simp [Delay.g, Delay.D,h,a,b]

theorem samePermutation : newForward.{u} = forward := funext reuse

theorem earlyImage : newForward '' tree (eps.{u} 0) = tree (eps 0) \ {0} := by
  rw [samePermutation,first_image]

theorem uniqueZero (x : Surreal.{u}) : newForward x = 0 ↔ x = E := by
  rw [samePermutation,zero_fibre]

theorem laterOnto {γ : Ordinal.{u}} (p : 0 < γ) (y : Surreal.{u}) (hy : y ∈ tree (eps γ)) :
    ∃ x ∈ tree (eps γ), newForward x = y := by
  rw [samePermutation]
  exact ⟨backward y,backward_preserves (eps_limit γ) ((phi_normal 1).strictMono p) y hy,(inverse_identities y).2⟩

theorem permutation : Function.Bijective newForward.{u} := by
  rw [samePermutation]
  exact ⟨Function.LeftInverse.injective (fun x => (inverse_identities x).1),
    fun y => ⟨backward y,(inverse_identities y).2⟩⟩

theorem ranks_new : VR newForward.{u} = 0 ∧ BVR newForward.{u} = 0 := by
  rw [samePermutation]
  exact forward_ranks

theorem zeroBirthday {x : Surreal.{u}} (h : newForward x = 0) : length x = eps 0 :=
  (congrArg length ((uniqueZero _).mp h)).trans length_E

open Dissertation.Phase2.Compounds.Syntax
open Dissertation.Phase2.Signs.Facts (epsilonField)
open Dissertation.Phase2.Signs.Growth (hit_generated)
open Dissertation.Selectors (step)

/-- The index of a gate may reach ε₀. A literal must be strictly shorter. -/
inductive Admitted : (Surreal.{u} → Surreal.{u}) → Prop
  | input : Admitted id
  | lit (c : Surreal.{u}) (h : length c < eps 0) : Admitted (fun _ => c)
  | unitStep : Admitted step
  | test {I : Type u} (a : I → Surreal.{u}) (h : ∀ i, length (a i) < eps 0) : Admitted (hit a)
  | delayedCut : Admitted (Delay.J (eps 0))
  | flag : Admitted flagX
  | gate (b : Ordinal.{u}) (h : b ≤ eps 0) : Admitted (Delay.g b)
  | add {f g} : Admitted f → Admitted g → Admitted (fun x => f x + g x)
  | sub {f g} : Admitted f → Admitted g → Admitted (fun x => f x - g x)
  | mul {f g} : Admitted f → Admitted g → Admitted (fun x => f x * g x)
  | comp {f g} : Admitted f → Admitted g → Admitted (f ∘ g)

theorem Admitted.generated {f : Surreal.{u} → Surreal.{u}} (h : Admitted f) :
    Generated (liftOne f) := by
  induction h with
  | input => exact .coord 0
  | lit c _ => exact .literal c
  | unitStep => exact generated_step
  | test a _ => exact hit_generated a
  | delayedCut => exact Delay.generated_J _
  | flag => exact Delay.generated_D _
  | gate b _ => exact Delay.generated_g b
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | comp _ _ a b => exact a.compose b

theorem gate_preserves {b : Ordinal.{u}} (l : b ≤ eps 0) (γ : Ordinal.{u}) :
    Preserves (Delay.g b) (eps γ) := by
  intro x hx
  rcases eq_or_lt_of_le (Ordinal.zero_le γ) with rfl | p
  · rw [Delay.product,Delay.off (eps_limit 0) hx,mul_zero,length_zero]
    exact (eps_limit 0).pos
  unfold Delay.g
  split
  · rw [length_ordinal]
    exact l.trans_lt ((phi_normal 1).strictMono p)
  · rw [length_zero]
    exact (eps_limit γ).pos

/-- Induction checks intermediate terms as well as their final value. -/
theorem Admitted.closed {f : Surreal.{u} → Surreal.{u}} (h : Admitted f) (γ : Ordinal.{u}) :
    Preserves f (eps γ) := by
  let A := epsilonField (eps_omega_fixed γ)
  induction h with
  | input => exact fun _ hx => hx
  | lit c hc => exact fun _ _ => hc.trans_le ((phi_normal 1).monotone (Ordinal.zero_le γ))
  | unitStep => intro x _; unfold step; split <;> first | exact A.zero_mem | exact A.one_mem
  | test a _ => intro x _; unfold hit; split <;> first | exact A.one_mem | exact A.zero_mem
  | delayedCut => exact fun x _ => A.sub_mem A.one_mem (Delay.output _ γ x)
  | flag => exact fun x _ => Delay.output _ γ x
  | gate b l => exact gate_preserves l γ
  | add _ _ a b => exact fun x hx => A.add_mem (a x hx) (b x hx)
  | sub _ _ a b => exact fun x hx => A.sub_mem (a x hx) (b x hx)
  | mul _ _ a b => exact fun x hx => A.mul_mem (a x hx) (b x hx)
  | comp _ _ a b => exact preserves_comp a b

theorem new_admitted : Admitted newForward.{u} := by
  have m : Admitted (mark low.{u}) :=
    .test (fun i : ULift.{u} ℕ => low i.down) (fun i => low_short i.down 0)
  have z : Admitted (point (0 : Surreal.{u})) :=
    .test (fun _ : ULift.{u} ℕ => 0) (fun _ => by rw [length_zero]; exact (eps_limit 0).pos)
  have one : Admitted (fun _ : Surreal.{u} => (1 : Surreal.{u})) :=
    .lit 1 (show (1 : Surreal.{u}) ∈ epsilonField (eps_omega_fixed 0) from Subfield.one_mem _)
  have g : Admitted (Delay.g (eps.{u} 0)) := .gate _ le_rfl
  have t := Admitted.input.sub g
  exact ((Admitted.input.add m).sub (g.mul (z.comp t))).sub
    (Admitted.flag.mul (m.comp (t.sub one)))

theorem new_generated : Generated (liftOne newForward.{u}) := new_admitted.generated

theorem new_closed (γ : Ordinal.{u}) : Preserves newForward (eps γ) := new_admitted.closed γ

/-- The actual earlier calls in each gate are D and strictly earlier gates. -/
theorem gate_dependencies {b : Ordinal.{u}} (l : b ≤ eps 0) (i : Option b.toType) :
    Admitted (fun x => Delay.earlier b i (fun _ => x)) := by
  cases i with
  | none => exact .flag
  | some j => exact .gate _ ((typein_lt_self j).le.trans l)

/-- The unit step uses field operations. All its rational Left values stay in the field. -/
theorem step_option (γ : Ordinal.{u}) {x : Surreal.{u}} (hx : length x < eps γ) :
    length (x / (1+x^2)) < eps γ := by
  let A := epsilonField (eps_omega_fixed γ)
  exact A.div_mem hx (A.add_mem A.one_mem (A.pow_mem hx 2))

theorem delay_option {a : Ordinal.{u}} (l : a < eps 0) :
    Admitted (fun x => -step (x - toSurreal a)) := by
  have c := Admitted.lit (toSurreal a) ((length_ordinal a).trans_lt l)
  have z := Admitted.lit (0 : Surreal.{u}) (length_zero.trans_lt (eps_limit 0).pos)
  have e : (fun x => -step (x - toSurreal a)) = (fun x => 0 - step (x - toSurreal a)) :=
    funext fun _ => (_root_.zero_sub _).symm
  rw [e]
  exact z.sub (Admitted.unitStep.comp (Admitted.input.sub c))

theorem indicator_option {I : Type u} {a : I → Surreal.{u}}
    (l : ∀ i, length (a i) < eps 0) (i : I) :
    Admitted (fun x => leftValue a x i) := by
  have t := Admitted.input.sub (.lit (a i) (l i))
  exact (Admitted.lit 0 (length_zero.trans_lt (eps_limit 0).pos)).sub (t.mul t)

theorem gate_option {a b : Ordinal.{u}} (h : a < b) (l : b ≤ eps 0) :
    Admitted (Delay.left a) :=
  ((Admitted.gate a (h.le.trans l)).add .flag).sub
    (.lit 1 (show (1 : Surreal.{u}) ∈ epsilonField (eps_omega_fixed 0) from Subfield.one_mem _))

end Dissertation.Inverse
