import SurrealAnalysis.Adjunction.P2CompoundOmega
import SurrealAnalysis.Adjunction.P2CompoundMultiplication
import SurrealAnalysis.Uniformity.P2CompoundMinimal

/-! Composition and the generated class. Identity, coefficients and
coordinate variables suffice before the three checked adjunctions. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
variable {n : ℕ} {f g : Op.{u} n}

theorem Generated.neg (hf : Generated f) : Generated (fun x => -f x) :=
  .comp (a := fun _ => f) generated_neg (fun _ => hf)

theorem Generated.add (hf : Generated f) (hg : Generated g) :
    Generated (fun x => f x + g x) := by
  apply Generated.comp (a := ![f,g]) generated_add
  intro i
  obtain ⟨i,h⟩ := i
  have q : i = 0 ∨ i = 1 := by omega
  rcases q with rfl|rfl
  · exact hf
  · exact hg

theorem Generated.sub (hf : Generated f) (hg : Generated g) :
    Generated (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Generated.mul (hf : Generated f) (hg : Generated g) :
    Generated (fun x => f x * g x) := by
  apply Generated.comp (a := ![f,g]) generated_mul
  intro i
  obtain ⟨i,h⟩ := i
  have q : i = 0 ∨ i = 1 := by omega
  rcases q with rfl|rfl
  · exact hf
  · exact hg

theorem Generated.compose {f g : Op.{u} 1} (hf : Generated f) (hg : Generated g) :
    Generated (fun x => f (fun _ => g x)) :=
  .comp (a := fun _ => g) hf (fun _ => hg)

structure Closed (K : ∀ k, Op.{u} k → Prop) : Prop where
  constant : ∀ {n} c, K n (fun _ => c)
  variable_ : ∀ {n} i, K n (fun x => x i)
  comp : ∀ {k n} {g : Op k} {a : Fin k → Op n},
    K k g → (∀ i, K n (a i)) → K n (fun x => g (fun i => a i x))
  adj : ∀ {n} {f : Op n} {I : Type u} {ar : I → ℕ} {G : ∀ i, Op (ar i)} {T : Rule n ar},
    (∀ i, K (ar i) (G i)) → Accepted G T f → K n f

theorem Generated.minimal {K : ∀ k, Op.{u} k → Prop} (h : Closed K)
    (q : Generated f) : K n f := by
  induction q with
  | literal c => exact h.constant c
  | coord i => exact h.variable_ i
  | comp _ _ a b => exact h.comp a b
  | adj _ _ r ih => exact h.adj ih r

theorem generated_closed : Closed.{u} (fun _ => Generated) :=
  ⟨fun c => .literal c,fun i => .coord i,fun p q => .comp p q,
    fun {_ _ _ _ _ T} h a => .adj T h a⟩

def WithRing (K : ∀ k, Op.{u} k → Prop) :=
  Closed K ∧ K 1 (fun x => -x 0) ∧ K 2 (fun x => x 0 + x 1) ∧ K 2 (fun x => x 0 * x 1)

theorem unchanged : Generated f ↔ ∀ K, WithRing K → K n f :=
  ⟨fun a _ b => a.minimal b.1,
    fun h => h (fun _ => Generated) ⟨generated_closed,generated_neg,generated_add,generated_mul⟩⟩

theorem shifted_genetic :
    Generated (fun x : Inputs.{u} 2 => x 0 + x 1 - 1) ∧
    Generated (fun x : Inputs.{u} 2 => x 0 * x 1 - 1) ∧
    Generated (fun x : Inputs.{u} 1 => omegaMap (x 0 - 1)) :=
  ⟨generated_add.sub (.literal 1),generated_mul.sub (.literal 1),
    generated_omega.compose ((Generated.coord 0).sub (.literal 1))⟩

end Dissertation.Phase2.Compounds.Syntax
