import SurrealAnalysis.Uniformity.P2CompoundInputs

/-! §3.1. Retain the actual evaluated sides when composing operations.
This proves the relative assertion for a specified interpretation of
the option inequalities, including compositions and ground expressions. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B025 (stage_small)
open Dissertation.B060 (length)
variable {k n : ℕ} {f g : Op.{u} n}

structure Presented (z : Surreal.{u}) where
  sides : Sides.{u}
  good : Presents sides z
  smallL : Small.{u} sides.L
  smallR : Small.{u} sides.R

abbrev Interpretation (f : Op.{u} n) :=
  ∀ x C, Eval.SetInput C x → Presented (f x)

def constant (a : Surreal.{u}) : Interpretation (fun _ : Inputs n => a) :=
  fun _ _ _ => ⟨canonical a,canonical_presents a,
    stage_small _ (length a) (fun _ h => prior_shorter h.1),
    stage_small _ (length a) (fun _ h => prior_shorter h.1)⟩

def projection (i : Fin n) : Interpretation (fun x : Inputs.{u} n => x i) :=
  fun _ C h => ⟨C i,h.1 i,h.2.1 i,h.2.2 i⟩

def composePairs {g : Op.{u} k} {a : Fin k → Op.{u} n}
    (t : Interpretation g) (s : ∀ i, Interpretation (a i)) :
    Interpretation (fun x => g (fun i => a i x)) :=
  fun x C p => t _ (fun i => (s i x C p).sides)
    ⟨fun i => (s i x C p).good,fun i => (s i x C p).smallL,fun i => (s i x C p).smallR⟩

def adjoint {I : Type u} {ar : I → ℕ} {G : ∀ i, Op.{u} (ar i)} {T : Rule n ar}
    (a : Accepted G T f) : Interpretation f :=
  fun x C p => ⟨Eval.output (T.eval G f) p,Eval.equiv_uniformity.mpr a.2.2 x C p,
    Eval.small_values _ p,Eval.small_values _ p⟩

inductive Written : {n : ℕ} → {f : Op.{u} n} → Interpretation f → Prop
  | lit {n} (a : Surreal.{u}) : Written (constant (n := n) a)
  | coord {n} (i : Fin n) : Written (projection i)
  | comp {k n} {g : Op.{u} k} {a : Fin k → Op.{u} n}
      {t : Interpretation g} {s : ∀ i, Interpretation (a i)} :
      Written t → (∀ i, Written (s i)) → Written (composePairs t s)
  | adj {n} {f : Op n} {I : Type u} {ar : I → ℕ} {G : ∀ i, Op (ar i)} {T : Rule n ar}
      (a : Accepted G T f) : (∀ i, Generated (G i)) → Written (adjoint a)

theorem written_iff : Generated f ↔ ∃ t : Interpretation f, Written t := by
  constructor
  · intro h
    induction h with
    | literal c => exact ⟨_,.lit c⟩
    | coord i => exact ⟨_,.coord i⟩
    | comp _ _ hg ha =>
      obtain ⟨t,w⟩ := hg
      choose s hs using ha
      exact ⟨_,.comp w hs⟩
    | adj _ prev ok _ => exact ⟨_,.adj ok prev⟩
  · rintro ⟨t,h⟩
    induction h with
    | lit c => exact .literal c
    | coord i => exact .coord i
    | comp _ _ t s => exact .comp t s
    | adj a prev => exact .adj _ prev a

def Obeys (t : Interpretation f) (g : Op.{u} n) :=
  ∀ x C (p : Eval.SetInput C x), Between (t x C p).sides (g x)

theorem evaluated_minimal (h : Generated f) :
    ∃ t : Interpretation f, Written t ∧ Obeys t f ∧ ∀ g, Obeys t g → Relative f g := by
  obtain ⟨t,w⟩ := written_iff.mp h
  refine ⟨t,w,fun x C p => (t x C p).good.1,fun g q => ?_⟩
  exact relative_of_between (fun x => (t x _ (Eval.canonical_input x)).good)
    (fun x => q x _ (Eval.canonical_input x))

end Dissertation.Phase2.Compounds.Syntax
