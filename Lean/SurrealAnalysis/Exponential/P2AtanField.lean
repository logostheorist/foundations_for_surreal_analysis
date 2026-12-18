import SurrealAnalysis.Exponential.P2AtanTransfer
import SurrealAnalysis.Fields.P2CuestaRealHull

/-! Reduce transfer to ordinary real closed fields. Only the three
arguments and the embedded real field need to belong to one small field. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Atan
open Cuesta Cuesta.Ehrlich
open scoped Dissertation.Phase2.Cuesta

def RCFTransfer := ∀ (K : Type (u+1)) [LinearOrderedField K] [Small.{u} K],
  OrderedClosed.{u+1} K → ∀ i : ℝ →+* K, StrictMono i →
    ∀ a b s m, Test ℝ a b s m → Test K a b s m

theorem restrict_run (F : Subfield Surreal.{u}) (x y z : F) (a : Expr) :
    (↑(a.run x y z) : Surreal) = a.run (↑x : Surreal) ↑y ↑z := by
  have lt (v w : F) : v < w ↔ (↑v : Surreal) < ↑w := Iff.rfl
  induction a <;> simp only [Expr.run, apply_ite, lt, Subfield.coe_add, Subfield.coe_sub, Subfield.coe_mul, Subfield.coe_div,  *] <;> first | split <;> simp [*] | simp [*]

theorem transfer (h : RCFTransfer.{u}) : Transfer.{u} := by
  intro a b s m p x y z hx hy hz xy yz xz mid
  let S := Set.range real.{u} ∪ ({x,y,z} : Set Surreal)
  have : Small.{u} S := by unfold S; infer_instance
  obtain ⟨F,sm,sub,f,r⟩ := small_field S
  let i := real.codRestrict F (fun t => sub (.inl ⟨t,rfl⟩))
  let X : F := ⟨x,sub (.inr (by simp))⟩
  let Y : F := ⟨y,sub (.inr (by simp))⟩
  let Z : F := ⟨z,sub (.inr (by simp))⟩
  have q := h F (maximal_of_initial f r) i (fun _ _ e => real_strict e) a b s m p
    X Y Z ⟨hx.1,hx.2⟩ ⟨hy.1,hy.2⟩ ⟨hz.1,hz.2⟩
    (fun e => xy (congrArg Subtype.val e)) (fun e => yz (congrArg Subtype.val e))
    (fun e => xz (congrArg Subtype.val e)) mid
  change if s then a.run (↑X : Surreal) ↑Y ↑Z < b.run ↑X ↑Y ↑Z
    else a.run (↑X : Surreal) ↑Y ↑Z ≤ b.run ↑X ↑Y ↑Z
  rw [← restrict_run,← restrict_run]
  split at q <;> simp only [*, if_true, if_false] <;> exact q

end Dissertation.Phase2.Compounds.Atan
