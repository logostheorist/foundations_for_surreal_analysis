import SurrealAnalysis.Atomic.P2AtomicSpectrum
import SurrealAnalysis.Exponential.P2ExpAddition

/-! Separate the verified group law from closure and the scale formula. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic.Concrete
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Compounds.Exponential

theorem native_pair : Pair candidate.{u} logValue := pair addition

theorem native_inputs (ec : ∀ d, Preserves candidate.{u} (eps d))
    (lc : ∀ d (y : Surreal.{u}), 0 < y → length y < eps d → length (logValue y) < eps d)
    (scale : Dissertation.ExpDiagram.Relation candidate.{u} Growth.g) :
    Inputs candidate.{u} logValue :=
  ⟨native_pair,ec,lc,scale⟩

end Dissertation.Phase2.Signs.Atomic.Concrete
