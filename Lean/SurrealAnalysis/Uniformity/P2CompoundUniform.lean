import SurrealAnalysis.Adjunction.GeneticSyntax
import SurrealAnalysis.Cuts.BirthdayCuts

/-! §3.1. Evaluated option sets for a total interpretation. The syntax of
individual terms is immaterial for this equivalence. Parameterize the
evaluation by each term's own mask, fixed before simplification. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Eval
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Dissertation.B060 (length)
variable {k m : ℕ}

def SetInput (C : Fin k → Sides.{u}) (x : Inputs k) :=
  PresentsTuple C x ∧ (∀ i, Small.{u} (C i).L) ∧ ∀ i, Small.{u} (C i).R

theorem canonical_input (x : Inputs.{u} k) : SetInput (fun i => canonical (x i)) x :=
  ⟨fun _ => canonical_presents _,
   fun i => Dissertation.B025.stage_small _ (length (x i)) (fun _ h => prior_shorter h.1),
   fun i => Dissertation.B025.stage_small _ (length (x i)) (fun _ h => prior_shorter h.1)⟩

structure Terms (k : ℕ) where
  index : Type u
  mask : index → Mask k
  value : ∀ i (x : Inputs.{u} k) (C : Fin k → Sides), SetInput C x →
    Assign C (mask i).left (mask i).right → Surreal

variable {x : Inputs.{u} k} {C : Fin k → Sides}

abbrev Args (T : Terms.{u} k) (C : Fin k → Sides.{u}) :=
  Σ i, Assign C (T.mask i).left (T.mask i).right

def values (T : Terms.{u} k) (p : SetInput C x) :=
  Set.range (fun a : Args T C => T.value a.1 x C p a.2)

theorem mem_values {T : Terms.{u} k} {p : SetInput C x} {y : Surreal.{u}} :
    y ∈ values T p ↔ ∃ i a, T.value i x C p a = y := by
  exact ⟨fun ⟨⟨i,a⟩,h⟩ => ⟨i,a,h⟩,fun ⟨i,a,h⟩ => ⟨⟨i,a⟩,h⟩⟩

theorem small_values (T : Terms.{u} k) (p : SetInput C x) : Small.{u} (values T p) := by
  haveI : ∀ i, Small.{u} (C i).L := p.2.1
  haveI : ∀ i, Small.{u} (C i).R := p.2.2
  haveI : Small.{u} (Args T C) := by
    unfold Args Assign Slots
    infer_instance
  exact small_range _

structure Rule (k : ℕ) where
  left : Terms.{u} k
  right : Terms.{u} k

def output (T : Rule.{u} k) (p : SetInput C x) : Sides.{u} :=
  ⟨values T.left p,values T.right p⟩

theorem output_exists (T : Rule.{u} k) (p : SetInput C x) (s : Separated (output T p)) :
    ∃! y, Presents (output T p) y := by
  haveI : Small.{u} (output T p).L := small_values T.left p
  haveI : Small.{u} (output T p).R := small_values T.right p
  exact small_value s

def Uniform (T : Rule.{u} k) (f : Op k) :=
  ∀ x C (p : SetInput C x), Presents (output T p) (f x)

def Tests (T : Rule.{u} k) (f : Op k) :=
  ∀ x C (p : SetInput C x), Between (output T p) (f x) ∧ Dominates (output T p) (canonical (f x))

theorem equiv_uniformity {T : Rule.{u} k} {f : Op k} :
    Uniform T f ↔ Tests T f :=
  ⟨fun h x C p => output_test.mp (h x C p), fun h x C p => output_test.mpr (h x C p)⟩

theorem canonical_value {T : Rule.{u} k} {f : Op k} (u : Uniform T f) (x : Inputs k) :
    Presents (output T (canonical_input x)) (f x) :=
  u x _ (canonical_input x)

theorem compose {H : Fin k → Rule.{u} m} {h : Fin k → Op.{u} m} {T : Rule.{u} k} {g : Op k}
    (inner : ∀ i, Uniform (H i) (h i)) (outer : Tests T g)
    {x : Inputs m} {C : Fin m → Sides} (p : SetInput C x) :
    ∃ q : SetInput (fun i => output (H i) p) (fun i => h i x),
      Presents (output T q) (g (fun i => h i x)) := by
  have q : SetInput (fun i => output (H i) p) (fun i => h i x) :=
    ⟨fun i => inner i x C p,fun i => small_values (H i).left p,
      fun i => small_values (H i).right p⟩
  exact ⟨q,equiv_uniformity.mpr outer _ _ q⟩

def Bracket (y x z : Inputs.{u} k) :=
  (∀ i, y i ≤ x i ∧ x i ≤ z i) ∧ ∃ i, y i < x i ∧ x i < z i

theorem slot_strict (p : SetInput C x) (l r : Fin k → Prop) (a : Assign C l r) :
    (∀ i, (a.1 i).val < x i.val) ∧ ∀ i, x i.val < (a.2 i).val :=
  ⟨fun i => (p.1 i).1.1 _ (a.1 i).property, fun i => (p.1 i).1.2 _ (a.2 i).property⟩

theorem bracket_insufficient :
    ∃ y x z : Inputs.{u} 2, Bracket y x z ∧ y 1 = x 1 ∧ x 1 = z 1 := by
  refine ⟨![-1,0],![0,0],![1,0],⟨?_,⟨0,neg_lt_zero.mpr zero_lt_one,zero_lt_one⟩⟩,rfl,rfl⟩
  intro i
  obtain ⟨i,h⟩ := i
  have q : i = 0 ∨ i = 1 := by omega
  rcases q with rfl|rfl
  · exact ⟨(neg_lt_zero.mpr zero_lt_one).le,zero_le_one⟩
  · exact ⟨le_rfl,le_rfl⟩

end Dissertation.Phase2.Compounds.Eval
