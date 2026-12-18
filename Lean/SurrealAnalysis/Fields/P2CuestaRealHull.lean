import SurrealAnalysis.Fields.P2CuestaRealClosed

/-! The generated real-closed subfield by ordered algebraic maximality.
The comparison fields may have arbitrary size. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
universe v
open Polynomial
variable {F : Subfield Surreal.{u}} {K : Type v} [LinearOrderedField K] {i : F →+* K} {a : K}

open Dissertation.Phase2.Witness.Hull (RootClosed Over over_iff)
variable {B : Subfield Surreal.{u}}

universe w
/-- Maximality against ordered algebraic extensions. The extension field
is allowed to have arbitrary other elements as well. -/
def OrderedClosed (L : Type w) [LinearOrderedField L] :=
  ∀ {E : Type v} [LinearOrderedField E] (j : L →+* E), StrictMono j →
    ∀ p : L[X], p ≠ 0 → ∀ y : E, p.eval₂ j y = 0 → y ∈ Set.range j

theorem surreal_closed : OrderedClosed.{v} Surreal.{u} :=
  fun _j mj q nz _ h => real_closed _ mj q nz h

theorem roots_inf (r : RootClosed F) (b : RootClosed B) : RootClosed (F ⊓ B) := by
  intro p nz h z e
  exact ⟨r p nz (fun j m => (h j m).1) z e,b p nz (fun j m => (h j m).2) z e⟩

theorem initial_inf (s : Initial F) (t : Initial B) : Initial (F ⊓ B : Subfield Surreal) :=
  fun y h z p => ⟨s y h.1 z p,t y h.2 z p⟩

theorem polynomial_stage (f : Initial F) (r : RootClosed F) (p : F[X]) :
    ∃ B : Subfield Surreal.{u}, ∃ l : B ≤ F, Small.{u} B ∧ Initial B ∧ RootClosed B ∧
      ∃ q : B[X], q.map (Subfield.inclusion l) = p := by
  let S := Set.range fun n => (p.coeff n).val
  have : Small.{u} S := by unfold S; infer_instance
  obtain ⟨D,sm,s,g,d⟩ := small_field S
  let B := F ⊓ D
  have l : B ≤ F := inf_le_left
  have k : Small.{u} B := small_of_injective (f := Subfield.inclusion
    (show B ≤ D from inf_le_right)) (RingHom.injective _)
  refine ⟨B,l,k,initial_inf f g,roots_inf r d,?_⟩
  have h : Over (B : Set Surreal) (p.map F.subtype) := by
    intro j _
    rw [coeff_map]
    exact ⟨(p.coeff j).property,s ⟨j,rfl⟩⟩
  obtain ⟨q,e⟩ := (mem_lifts _).1 (over_iff.1 h)
  refine ⟨q,map_injective F.subtype F.subtype.injective ?_⟩
  rw [map_map]
  exact e

theorem maximal_of_initial (f : Initial F) (r : RootClosed F) :
    OrderedClosed.{v} F := by
  intro E _ j mj p nz y h
  obtain ⟨D,l,sm,g,d,q,rfl⟩ := polynomial_stage f r p
  rw [eval₂_map] at h
  have nq : q ≠ 0 := by rintro rfl;exact nz (Polynomial.map_zero _)
  have m : StrictMono (j.comp (Subfield.inclusion l)) := fun _ _ k => mj k
  obtain ⟨b,e⟩ := small_maximal g d m q nq h
  exact ⟨Subfield.inclusion l b,e⟩

theorem roots_of_maximal (f : OrderedClosed.{u+1} F) : RootClosed F := by
  intro p nz h y e
  obtain ⟨q,rfl⟩ := (mem_lifts _).1 (over_iff.1 h)
  have nq : q ≠ 0 := by rintro rfl;exact nz (Polynomial.map_zero _)
  rw [eval_map] at e
  obtain ⟨b,rfl⟩ := f F.subtype (fun _ _ k => k) q nq y e
  exact b.property

theorem maximal_iff (f : Initial F) :
    OrderedClosed.{u+1} F ↔ RootClosed F := ⟨roots_of_maximal,maximal_of_initial f⟩

theorem rootHull_maximal {S : Set Surreal.{u}} (s : Initial S) :
    OrderedClosed.{v} (rootHull S) :=
  maximal_of_initial (rootHull_initial s) (rootHull_closed S)

/-- Ehr2001d. The actual generated subfield is initial and real closed
in the ordered algebraic maximality sense. The base may be any initial
set. Leastness holds among all real-closed subfields containing it. -/
theorem generated_real_closed {S : Set Surreal.{u}} (init : Initial S) {C : Sides.{u}}
    (p : Presents C x) (l : C.L ⊆ S) (t : C.R ⊆ S) :
    Initial (rootHull (insert x S)) ∧ OrderedClosed.{v} (rootHull (insert x S)) ∧
    (insert x S ⊆ rootHull (insert x S)) ∧
    ∀ D : Subfield Surreal.{u}, OrderedClosed.{u+1} D → insert x S ⊆ D → rootHull (insert x S) ≤ D :=
  ⟨rootHull_initial (initial_insert init p l t),rootHull_maximal (initial_insert init p l t),
    rootHull_contains _,fun _ u k => rootHull_le k (roots_of_maximal u)⟩

end Dissertation.Phase2.Cuesta.Ehrlich
