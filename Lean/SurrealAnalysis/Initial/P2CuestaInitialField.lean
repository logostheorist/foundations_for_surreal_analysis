import SurrealAnalysis.Initial.P2CuestaDivisible
import SurrealAnalysis.Uniformity.P2CuestaRecursion
import Mathlib.Algebra.Field.Subfield

/-! For a subfield F of the surreals, the elements all of whose prefixes
lie in F form a subfield. This gives an initial field closure operation. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

variable {F : Subfield Surreal.{u}}

theorem good_one (F : Subfield Surreal.{u}) : Good F 1 := by
  have h := initial_integers.{u} 1 ⟨1,Int.cast_one⟩
  exact h.mono (fun _ ⟨k,e⟩ => e ▸ F.intCast_mem k)

theorem good_minus (p : Good F x) : Good F (-x) := good_neg (G := F.toAddSubgroup) p

theorem good_plus (p : Good F x) (q : Good F y) : Good F (x+y) :=
  good_sum (G := F.toAddSubgroup) p q

theorem good_times (p : Good F x) (q : Good F y) : Good F (x*y) :=
  good_product (G := F.toAddSubgroup) (fun _ m _ k => F.mul_mem m k) p q

theorem good_positive_inverse (h : 0 < x) (p : Good F x) : Good F x⁻¹ := by
  induction x using (InvImage.wf length Ordinal.lt_wf).induction with
  | h x ih =>
    have step (a b) (ha : Prior a x) (k : 0 < a) (m : Good F b) : Good F (Inverse.step x a b) := by
      rw [Inverse.step,div_eq_mul_inv,sub_eq_add_neg]
      have g := p.restrict ha.1
      exact good_times (good_plus (good_one F) (good_times (good_plus g (good_minus p)) m))
        (ih a (prior_shorter ha) k g)
    have all (s b) (m : Inverse.Generated (canonical x) x s b) : Good F b := by
      induction m with
      | zero => exact good_zero F.toAddSubgroup
      | rl t _ r => exact step _ _ t.1 (h.trans t.2) r
      | lr t k _ r => exact step _ _ t.1 k r
      | ll t k _ r => exact step _ _ t.1 k r
      | rr t _ r => exact step _ _ t.1 (h.trans t.2) r
    exact good_cut (Inverse.reciprocal_uniform h (canonical_presents x)) (F.inv_mem p.mem)
      (all true) (all false)

theorem good_inverse (p : Good F x) : Good F x⁻¹ := by
  rcases lt_trichotomy x 0 with l|rfl|r
  · simpa only [inv_neg,neg_neg] using good_minus (good_positive_inverse (neg_pos.2 l) (good_minus p))
  · rw [inv_zero]; exact p
  · exact good_positive_inverse r p

def core (F : Subfield Surreal.{u}) : Subfield Surreal.{u} where
  carrier := {x | Good F x}
  zero_mem' := good_zero F.toAddSubgroup
  one_mem' := good_one F
  add_mem' := good_plus
  neg_mem' := good_minus
  inv_mem' := fun _ => good_inverse
  mul_mem' := good_times

theorem core_le (F : Subfield Surreal.{u}) : core F ≤ F := fun _ m => Good.mem m

theorem core_initial (F : Subfield Surreal.{u}) : Initial (core F) :=
  fun _ m _ p => Good.restrict m p

theorem initial_subfield {S : Set Surreal.{u}} (s : Initial S) :
    Initial (Subfield.closure S) := by
  have c : Subfield.closure S ≤ core (Subfield.closure S) :=
    Subfield.closure_le.2 (fun x h => (s x h).mono Subfield.subset_closure)
  exact fun _ h => c h

theorem initial_field_step (h : Initial F) {C : Sides.{u}}
    (p : Presents C x) (l : C.L ⊆ F) (r : C.R ⊆ F) :
    Initial (Subfield.closure (insert x (F : Set Surreal))) :=
  initial_subfield (initial_insert h p l r)

end Dissertation.Phase2.Cuesta.Ehrlich
