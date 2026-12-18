import SurrealAnalysis.Exponential.P2LogInfinite

/-! Theorem 2 on the whole positive cone, with the partial-function
convention of §3.1. Terms have finite depth and are filtered individually.
The only calls of log are at positive members of the supplied sides. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.PositiveLog
open Dissertation.B025 Dissertation.SurdReview Cuesta Cuesta.Ehrlich Signs
open scoped Dissertation.Phase2.Cuesta
open Exponential

inductive Term (S : Set Surreal.{u}) : Surreal.{u} → Prop
  | input {a} : a ∈ S → Term S a
  | zero : Term S 0
  | one : Term S 1
  | add {a b} : Term S a → Term S b → Term S (a+b)
  | neg {a} : Term S a → Term S (-a)
  | mul {a b} : Term S a → Term S b → Term S (a*b)
  | inv {a} : Term S a → a ≠ 0 → Term S a⁻¹
  | exp {a} : Term S a → Term S (candidate a)
  | sqrt {a} : Term S a → 0 < a → Term S (RootCut.root a)

def terms (S : Set Surreal.{u}) : Subfield Surreal.{u} where
  carrier := Term S
  zero_mem' := .zero
  one_mem' := .one
  add_mem' := .add
  neg_mem' := .neg
  mul_mem' := .mul
  inv_mem' := by
    intro a h
    by_cases e : a = 0
    · rw [e,inv_zero]; exact .zero
    exact .inv h e

theorem small_terms (S : Set Surreal.{u}) [Small.{u} S] : Small.{u} (terms S) := by
  let G : Witness.Hull.Operations.{u} :=
    ⟨ULift Bool,fun _ => 1,fun b t => if b.down then candidate (t 0) else RootCut.root (t 0)⟩
  let F := Witness.Hull.field G S
  have : Small.{u} F := field_small _ _
  apply small_subset (s := (F : Set Surreal))
  intro a h
  change Term S a at h
  induction h with
  | input h => exact Witness.Hull.included G S h
  | zero => exact F.zero_mem
  | one => exact F.one_mem
  | add _ _ h k => exact F.add_mem h k
  | neg _ h => exact F.neg_mem h
  | mul _ _ h k => exact F.mul_mem h k
  | inv _ _ h => exact F.inv_mem h
  | @exp a _ h => exact Witness.Hull.preserved G S ⟨true⟩ (fun _ => a) (fun _ => h)
  | @sqrt a _ _ h => exact Witness.Hull.preserved G S ⟨false⟩ (fun _ => a) (fun _ => h)

def banks (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  let S := RootCut.seeds logValue x A
  ⟨{a | Term S a ∧ candidate a < x},{a | Term S a ∧ x < candidate a}⟩

theorem small_banks (x : Surreal.{u}) (A : Sides.{u}) [Small.{u} A.L] [Small.{u} A.R] :
    Small.{u} (banks x A).L ∧ Small.{u} (banks x A).R := by
  have := RootCut.small_seeds logValue x A
  have := small_terms (RootCut.seeds logValue x A)
  exact ⟨small_subset (s := (terms (RootCut.seeds logValue x A) : Set Surreal)) (fun _ h => h.1),
    small_subset (s := (terms (RootCut.seeds logValue x A) : Set Surreal)) (fun _ h => h.1)⟩

variable {x z : Surreal.{u}} {A : Sides.{u}}

theorem uniform (px : 0 < x) (p : Presents A x) [Small.{u} A.L] [Small.{u} A.R] : Presents (banks x A) (logValue x) := by
  have eq := exp_log onto px
  have inc := exponential.{u}.2.1
  have b : Between (banks x A) (logValue x) :=
    ⟨fun _ h => inc.lt_iff_lt.mp (h.2.trans_eq eq.symm),
      fun _ h => inc.lt_iff_lt.mp (eq.trans_lt h.2)⟩
  obtain ⟨z,h,_⟩ := exists_value ⟨_,b⟩
  by_cases bad : z = logValue x
  · exact bad ▸ h
  let S := RootCut.seeds logValue x A
  have m : Match (terms S) (logValue x) z := by
    refine ⟨fun _ k => Term.exp k,?_,?_,?_,?_⟩
    · intro a k
      by_cases q : 0 < a
      · exact Term.sqrt k q
      rw [RootCut.root,dif_neg q]
      exact Term.zero
    · rw [eq]
      exact Term.input (Set.mem_insert _ _)
    · exact fun a k l => h.1.1 a ⟨k,(inc l).trans_eq eq⟩
    exact fun a k l => h.1.2 a ⟨k,eq.symm.trans_lt (inc l)⟩
  have image : Between A (candidate z) := by
    constructor
    · intro a k
      rcases le_or_gt a 0 with q|q
      · exact q.trans_lt (exponential.1 z)
      have g := exp_log onto q
      have l := h.1.1 (logValue a) ⟨.input (.inr ⟨a,⟨.inl k,q⟩,rfl⟩),g.trans_lt (p.1.1 _ k)⟩
      exact g.symm.trans_lt (inc l)
    intro a k
    have q := px.trans (p.1.2 _ k)
    have g := exp_log onto q
    have l := h.1.2 (logValue a) ⟨.input (.inr ⟨a,⟨.inr k,q⟩,rfl⟩),(p.1.2 _ k).trans_eq g.symm⟩
    exact (inc l).trans_eq g
  have good : Between (sides candidate z (banks x A)) x := by
    constructor
    · rintro _ (rfl|⟨t,k,w,hw,rfl⟩)
      · exact px
      have ht : t ∈ terms S := k.elim And.left And.left
      have ne : t ≠ logValue x := fun e => k.elim
        (fun a => a.2.ne ((congrArg candidate e).trans eq))
        (fun a => a.2.ne' ((congrArg candidate e).trans eq))
      exact (m.left ht ne bad hw).trans_eq eq
    rintro _ ⟨t,k,w,hw,rfl⟩
    have ht : t ∈ terms S := k.elim And.left And.left
    have ne : t ≠ logValue x := fun e => k.elim
      (fun a => a.2.ne ((congrArg candidate e).trans eq))
      (fun a => a.2.ne' ((congrArg candidate e).trans eq))
    exact (lt_div_iff₀ hw.1).mpr (by rw [← eq]; exact m.right ht ne bad hw)
  have limit : Presents (sides candidate z (banks x A)) (candidate z) := by
    rw [sides_eq h]
    exact solution _ _ h (small_banks x A).1 (small_banks x A).2
  exact (bad (inc.injective ((extends_antisymm (simplest limit good)
    (simplest p image)).trans eq.symm))).elim

end Dissertation.Phase2.Compounds.PositiveLog
