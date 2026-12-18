import SurrealAnalysis.Ranks.P2SignFamilies
import SurrealAnalysis.Theories.P2WitnessFragment

/-! Heights in the retained base-model treatment. Every actual symbol,
including each nullary, must be compiled over the supplied operations. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Selection
open FirstOrder FirstOrder.Language Dissertation.B060 Dissertation.SurdReview
open Signs Ordinal
variable {L : Language.{v,w}} [L.Structure Surreal.{u}] {I : Type u}
  {ar : I → ℕ} {m : Ordinal.{u}}

def Compiled (L : Language.{v,w}) [L.Structure Surreal.{u}]
    (G : ∀ i, Inputs.{u} (ar i) → Surreal.{u}) :=
  ∀ {n} (s : L.Functions n), Built G (fun x => Structure.funMap s x)

theorem mixed {G : ∀ i, Inputs.{u} (ar i) → Surreal.{u}}
    (c : Compiled L G) (b : ∀ i, Invariant (G i) m) (γ : Ordinal.{u}) :
    ClosedAt L length (phi (m+1) γ) :=
  fun s => built_closed Facts.fieldTrees b (c s) γ

def cutoff (m γ : Ordinal.{u}) := if m = 0 then eps γ else phi (m+2) γ

theorem unary (F : I → Surreal.{u} → Surreal.{u})
    (c : Compiled (ar := fun _ => 1) L (fun i => liftOne (F i)))
    (b : (⨆ i, VR (F i)) ≤ ↑m) (γ : Ordinal.{u}) :
    ClosedAt L length (cutoff m γ) := by
  have k (i : I) := (le_iSup (fun j => VR (F j)) i).trans b
  unfold cutoff
  split
  next e =>
    subst m
    intro n g
    simpa only [zero_add,eps] using mixed (m := 0) c (fun i => (lift_bound _ _).mpr (Ranks.zero_bridge _ (k i))) γ g
  next =>
    intro n g
    rw [show m+2 = m+1+1 by rw [add_assoc,one_add_one_eq_two] ]
    refine mixed (m := m+1) c ?_ γ g
    intro i
    apply (lift_bound _ _).mpr
    rw [WithTop.coe_add,WithTop.coe_one]
    exact (bridge _).2.trans (add_le_add_right (k i) _)

theorem base_model (T : Ordinal.{u}) (p : ClosedAt L length T) :
    (induced p) ⊨ trueFragment L (induced p) := self_fragment _ _

end Dissertation.Phase2.Witness.Selection
