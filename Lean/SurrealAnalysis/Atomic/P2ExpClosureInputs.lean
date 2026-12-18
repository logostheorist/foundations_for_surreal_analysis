import SurrealAnalysis.Atomic.P2ExpPair
import SurrealAnalysis.Exponential.P2ExpHahn

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic.Concrete
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Compounds.Exponential

variable (ec : ∀ d, Preserves candidate.{u} (eps d))
    (lc : ∀ d (y : Surreal.{u}), 0 < y → length y < eps d → length (logValue y) < eps d)
include ec lc

theorem closure_inputs : Inputs candidate.{u} logValue :=
  native_inputs ec lc scale_law

theorem closure_laws : Laws.{u} := ⟨addition,ec,lc,scale_law⟩

end Dissertation.Phase2.Signs.Atomic.Concrete
