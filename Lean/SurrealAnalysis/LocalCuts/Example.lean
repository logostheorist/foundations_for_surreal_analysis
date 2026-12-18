import SurrealAnalysis.Tameness.Endpoints
import SurrealAnalysis.Adjunction.GeneticSyntax

/-! A slot-free polynomial option. The literal c varies with T and need not
belong to the first stage. No bound on all ancestors is asserted. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

open Ordinal
open Dissertation.B060 (length_ordinal one_lt_phi phi_pos le_length VR)
open scoped Classical
local notation "oneS" => Ordinal.toSurreal 1

theorem one_pos : (0 : Surreal.{u}) < oneS := by
  rw [← Dissertation.B049.emb_zero]
  exact toSurreal.strictMono zero_lt_one

def poly (c x : Surreal.{u}) := x * (x - c)
def flag (c x : Surreal.{u}) : Surreal.{u} := if poly c x = 0 then oneS else 0
def term (c x : Surreal.{u}) := 0 - poly c x * poly c x

theorem flag_cut (c x : Surreal.{u}) : Presents ⟨{term c x},∅⟩ (flag c x) := by
  by_cases h : poly c x = 0
  · rw [flag,if_pos h,term,h,zero_mul,_root_.sub_zero]
    refine ⟨⟨?_,fun _ k => False.elim k⟩,?_⟩
    · rintro _ rfl
      exact one_pos
    · intro y hy
      have p := hy.1 0 rfl
      rw [length_ordinal,← Ordinal.succ_zero]
      apply Order.succ_le_iff.mpr
      apply toSurreal.lt_iff_lt.mp
      rw [Dissertation.B049.emb_zero]
      exact p.trans_le (le_length y)
  · rw [flag,if_neg h]
    refine ⟨⟨?_,fun _ k => False.elim k⟩,fun _ _ => ?_⟩
    · rintro _ rfl
      exact sub_neg.mpr (mul_self_pos.mpr h)
    · rw [length_zero]
      exact Ordinal.zero_le _

theorem flag_ranks (c : Surreal.{u}) : BVR (flag c) = 0 ∧ VR (flag c) = 0 := by
  have h : BVR (flag c) ≤ 0 := by
    apply (uniform_iff _ 0).mpr
    intro a x _
    unfold flag
    split
    · rw [length_ordinal]
      exact one_lt_phi (Ordinal.succ_pos _) _
    · rw [length_zero]
      exact phi_pos (Ordinal.succ_pos _) _
  exact ⟨h.antisymm bot_le,((bridge _).1.trans h).antisymm bot_le⟩

theorem flag_level (c x : Surreal.{u}) : oneS ≤ flag c x ↔ x = 0 ∨ x = c := by
  unfold flag
  split
  next h => exact iff_of_true le_rfl (by simpa [poly,mul_eq_zero,sub_eq_zero] using h)
  next h => exact iff_of_false one_pos.not_le (by simpa [poly,mul_eq_zero,sub_eq_zero] using h)

open Dissertation.SurdReview.Genetic
def primitives (c : Surreal.{u}) (i : ULift.{u} Bool) : Op.{u} 0 :=
  fun _ => if i.down then c else 0

def leftTerm (c : Surreal.{u}) :
    Family (ar := fun _ => 0) (primitives c) (fun x : Inputs 1 => flag c (x 0)) where
  index := PUnit
  slots := fun _ => ⟨fun _ => False,fun _ => False⟩
  value := fun _ x _ => term c (x 0)
  syntax_ok := by
    intro _
    let literal := fun b : Bool => Expr.app (G := primitives c) (ar := fun _ => 0)
      (f := fun x : Inputs 1 => flag c (x 0)) (m := ⟨fun _ => False,fun _ => False⟩)
      (ULift.up b) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    have e := Expr.mul (.coord 0) (.sub (.coord 0) (literal true))
    exact Expr.sub (literal false) (.mul e e)

def noRight (c : Surreal.{u}) :
    Family (ar := fun _ => 0) (primitives c) (fun x : Inputs 1 => flag c (x 0)) where
  index := PEmpty
  slots := fun i => nomatch i
  value := fun i => nomatch i
  syntax_ok := fun i => nomatch i

theorem eval_flag (c : Surreal.{u}) (x : Inputs 1) :
    Presents (cuts (leftTerm c) (noRight c) x) (flag c (x 0)) := by
  have e : cuts (leftTerm c) (noRight c) x = ⟨{term c (x 0)},∅⟩ := by
    apply sides_ext
    · intro t
      constructor
      · rintro ⟨i,rfl⟩
        rfl
      · rintro rfl
        exact ⟨⟨PUnit.unit,(fun i => False.elim i.property),(fun i => False.elim i.property)⟩,rfl⟩
    · intro t
      exact ⟨fun ⟨i,_⟩ => PEmpty.elim i.fst,fun h => False.elim h⟩
  rw [e]
  exact flag_cut c (x 0)

theorem flag_admitted (c : Surreal.{u}) : Admitted (fun x : Inputs 1 => flag c (x 0)) :=
  ⟨Presentation.adj (ar := fun _ => 0) (G := primitives c)
    (fun _ => .literal _) ⟨leftTerm c,noRight c,fun x => (eval_flag c x).1,
      fun x => inverse_domination (eval_flag c x)⟩⟩

def level (c x : Surreal.{u}) := -oneS < x ∧ x < oneS ∧ oneS ≤ flag c x

theorem local_failure {T U : Ordinal.{u}} (h : 1 < T) (e : T < U) :
    ∃ c : Surreal.{u}, 0 < c ∧ c < oneS ∧ length c = T ∧
      Admitted (fun x : Inputs 1 => flag c (x 0)) ∧ BVR (flag c) = 0 ∧ VR (flag c) = 0 ∧
      ¬ Prior (S (level c) T) (S (level c) U) := by
  obtain ⟨c,l,r,hc,bad⟩ := delayed_point _ one_pos (by rwa [length_ordinal]) e
  refine ⟨c,l,r,hc,flag_admitted c,(flag_ranks c).1,(flag_ranks c).2,?_⟩
  have eq : level c = fun x => x = 0 ∨ x = c := by
    funext x
    apply propext
    rw [level,flag_level]
    refine ⟨fun k => k.2.2,fun a => ⟨?_,?_,a⟩⟩
    · exact (neg_lt_zero.mpr one_pos).trans_le (a.elim (fun k => k.ge) (fun k => l.le.trans_eq k.symm))
    · exact a.elim (fun k => k.trans_lt one_pos) (fun k => k.trans_lt r)
  rw [eq]
  exact bad
end Dissertation.B025
