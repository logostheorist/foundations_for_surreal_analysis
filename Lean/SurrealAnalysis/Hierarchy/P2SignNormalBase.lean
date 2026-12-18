import Mathlib.SetTheory.Ordinal.Topology

/-! Reconcile the order topology definition of a normal base with
the limit formulation used by the ordinal recursion. -/
namespace Dissertation.Phase2.OrdinalSum
universe u
theorem normal_base (f : Ordinal.{u} → Ordinal.{u}) :
    Ordinal.IsNormal f ↔ StrictMono f ∧ Continuous f :=
  Ordinal.isNormal_iff_strictMono_and_continuous f
end Dissertation.Phase2.OrdinalSum
