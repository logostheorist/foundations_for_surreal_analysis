import SurrealAnalysis.Ranks.P2SignRanks

/-! Polynomials in the input, named constants and pointwise generator values. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

inductive Expr : Type (u+1)
  | var
  | const (c : Surreal.{u})
  | gen (f : Unary.{u})
  | add (p q : Expr)
  | neg (p : Expr)
  | mul (p q : Expr)

namespace Expr

def value : Expr.{u} → Unary.{u}
  | var => id
  | const c => fun _ => c
  | gen f => f
  | add p q => value p + value q
  | neg p => -value p
  | mul p q => value p * value q

/-- Only ranks of leaves occurring in this expression enter the maximum. -/
def bound (rank : Unary.{u} → Rank.{u}) : Expr.{u} → Rank.{u}
  | var => 0
  | const c => rank (fun _ => c)
  | gen f => rank f
  | add p q => max (bound rank p) (bound rank q)
  | neg p => bound rank p
  | mul p q => max (bound rank p) (bound rank q)

theorem eval_le (r : Unary.{u} → Rank.{u}) (var0 : r id ≤ 0)
    (plus : ∀ f g, r (f+g) ≤ max (r f) (r g))
    (minus : ∀ f, r (-f) = r f)
    (prod : ∀ f g, r (f*g) ≤ max (r f) (r g))
    (p : Expr.{u}) : r p.value ≤ bound r p := by
  induction p with
  | var => exact var0
  | const _ | gen _ => exact le_rfl
  | add _ _ h k => exact (plus _ _).trans (max_le_max h k)
  | neg p h => exact (minus p.value).le.trans h
  | mul _ _ h k => exact (prod _ _).trans (max_le_max h k)

theorem idBVR : BVR (id : Unary.{u}) ≤ 0 := by
  rw [← WithTop.coe_zero,uniform_iff]
  exact fun _ _ h => h

variable (p : Expr.{u}) (d : Ordinal.{u})

theorem partial_VR : PVR p.value d ≤ bound (PVR · d) p :=
  eval_le (PVR · d) ((le_iSup (PVR id) d).trans vr_id.le)
    (fun f g => addPVR f g d) (fun f => negPVR f d) (fun f g => mulPVR f g d) p

theorem partial_BVR : PBVR p.value d ≤ bound (PBVR · d) p :=
  eval_le (PBVR · d) ((le_iSup (PBVR id) d).trans idBVR)
    (fun f g => addPBVR f g d) (fun f => negPBVR f d) (fun f g => mulPBVR f g d) p

theorem global_VR : VR p.value ≤ bound VR p :=
  eval_le VR vr_id.le vr_add_le_max vr_neg mulVR p

theorem global_BVR : BVR p.value ≤ bound BVR p :=
  eval_le BVR idBVR addBVR negBVR mulBVR p

end Expr
end Dissertation.Phase2.Signs.Ranks
