import SurrealAnalysis.Pairs.B046
import SurrealAnalysis.Surds.SurdProduct
import SurrealAnalysis.Trees.P2SignSequence

/-! §2.6. The codomain carries Hessenberg arithmetic throughout. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B047 Ordinal
open Dissertation.B060 (length length_add_le rho)
open scoped NaturalOps

structure PseudoAbsolute {R : Type u} {S : Type v} [Semiring R] [Semiring S] [LE S]
    (f : R → S) : Prop where
  detects : ∀ x, f x = 0 ↔ x = 0
  product : ∀ x y, f (x*y) ≤ f x * f y
  triangle : ∀ x y, f (x+y) ≤ f x + f y

def measured (f : Surreal.{u} → Ordinal.{u}) : Surreal.{u} → NatOrdinal.{u} :=
  fun x => toNatOrdinal (f x)

theorem conditions (f : Surreal.{u} → Ordinal.{u}) :
    PseudoAbsolute (measured f) ↔ (∀ x, f x = 0 ↔ x = 0) ∧
      (∀ x y, f (x*y) ≤ f x ⨳ f y) ∧ (∀ x y, f (x+y) ≤ f x ♯ f y) :=
  ⟨fun h => ⟨h.detects,h.product,h.triangle⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

/-- The remaining birthday obligation, in both directions. -/
theorem length_iff :
    PseudoAbsolute (measured length.{u}) ↔
      ∀ x y : Surreal.{u}, length (x*y) ≤ length x ⨳ length y :=
  (conditions _).trans ⟨fun h => h.2.1,fun h =>
    ⟨fun _ => Signs.length_eq_zero_iff,h,length_add_le⟩⟩

theorem support_measure : PseudoAbsolute (measured nu.{u}) :=
  (conditions _).mpr ⟨nu_zero_iff,nu_mul,nu_add⟩

theorem surd_measure : PseudoAbsolute (measured rho.{u}) :=
  (conditions _).mpr ⟨fun x => (B052.pseudo_absolute_value x x).1,
    fun x y => (B052.pseudo_absolute_value x y).2.1,
    fun x y => (B052.pseudo_absolute_value x y).2.2⟩

theorem pair_failure : ¬PseudoAbsolute (measured phi.{u}) := by
  intro h
  obtain ⟨x,y,a,b,c⟩ := B046.published_failure.{u}
  have bound := ((conditions _).mp h).2.1 x y
  rw [a,b,c,nmul_one] at bound
  norm_num at bound

end Dissertation.Phase2.Measures
