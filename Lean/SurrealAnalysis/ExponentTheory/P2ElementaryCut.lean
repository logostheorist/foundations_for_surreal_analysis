import SurrealAnalysis.Preimages.P2WitnessHeights
import SurrealAnalysis.Cuts.BirthdayCuts

/-! Realizing one-variable types by cuts. An endpoint description is
shared by the two extensions, as happens for a decomposition over an
elementary o-minimal base. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.ElementaryCut
open Dissertation.SurdReview Dissertation.B060 Dissertation.B025
open Ordinal
variable {A B : Type*} [LinearOrder A] [LinearOrder B]

inductive Region (A : Type*) where
  | before (a : A)
  | after (a : A)
  | point (a : A)
  | neg (s : Region A)
  | both (s t : Region A)

def holds (i : A → B) (x : B) : Region A → Prop
  | .before a => x < i a
  | .after a => i a < x
  | .point a => x = i a
  | .neg s => ¬ holds i x s
  | .both s t => holds i x s ∧ holds i x t

omit [LinearOrder A] in
theorem compare {U : Type*} [LinearOrder U] (i : A → B) (j : A → U)
    (x : B) (y : U) (l : ∀ a, i a < x ↔ j a < y) (r : ∀ a, x < i a ↔ y < j a)
    (s : Region A) : holds i x s ↔ holds j y s := by
  induction s with
  | before a => exact r a
  | after a => exact l a
  | point a =>
    simp only [holds,le_antisymm_iff,← not_lt,l,r]
  | neg s h => exact not_congr h
  | both s t h k => exact and_congr h k

theorem realize [Small.{u} A] (i : A → B) (m : StrictMono i) (j : A → Surreal.{u})
    (n : StrictMono j) (x : B) :
    ∃ y : Surreal.{u}, ∀ s : Region A, holds i x s ↔ holds j y s := by
  by_cases e : ∃ a, x = i a
  · obtain ⟨a,rfl⟩ := e
    exact ⟨j a,compare i j _ _ (fun _ => m.lt_iff_lt.trans n.lt_iff_lt.symm)
      (fun _ => m.lt_iff_lt.trans n.lt_iff_lt.symm)⟩
  let S : Sides.{u} := ⟨j '' {a | i a < x},j '' {a | x < i a}⟩
  haveI : Small.{u} S.L := small_image j _
  haveI : Small.{u} S.R := small_image j _
  have sep : Separated S := by
    rintro _ ⟨a,l,rfl⟩ _ ⟨b,r,rfl⟩
    exact n (m.lt_iff_lt.mp (lt_trans l r))
  obtain ⟨y,p,_⟩ := small_value sep
  have l (a) (h : i a < x) := p.1.1 _ ⟨a,h,rfl⟩
  have r (a) (h : x < i a) := p.1.2 _ ⟨a,h,rfl⟩
  refine ⟨y,compare i j _ _ (fun a => ⟨l a,?_⟩) (fun a => ⟨r a,?_⟩)⟩
  · exact fun h => lt_of_not_ge fun k => not_le_of_gt h
      (r a (k.lt_of_ne (fun v => e ⟨a,v⟩))).le
  · exact fun h => lt_of_not_ge fun k => not_le_of_gt h
      (l a (k.lt_of_ne (fun v => e ⟨a,v.symm⟩))).le

theorem type_in_tree [Small.{u} A] (i : A → B) (m : StrictMono i) (j : A → Surreal.{u})
    (n : StrictMono j) (x : B) (T : Ordinal.{u}) {I : Type*}
    (source : I → B → Prop) (target : I → Surreal.{u} → Prop)
    (decomp : ∀ φ, ∃ s : Region A, (∀ z, source φ z ↔ holds i z s) ∧
      ∀ y, target φ y ↔ holds j y s) :
    ∃ U > T, omega0 ^ U = U ∧ ∃ y : Tree U, ∀ φ, source φ x ↔ target φ y.val := by
  obtain ⟨y,c⟩ := realize i m j n x
  obtain ⟨U,h,e,_⟩ := fixed_budget id (max T (length y))
  refine ⟨U,(max_lt_iff.mp h).1,e,⟨y,(max_lt_iff.mp h).2⟩,fun φ => ?_⟩
  obtain ⟨s,a,b⟩ := decomp φ
  exact (a x).trans ((c s).trans (b y).symm)

end Dissertation.Phase2.Witness.ElementaryCut
