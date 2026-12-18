import SurrealAnalysis.Paths.P2PathRank

/-! The dominant path ignores the real coefficient at the first step.
All successor choices are leaders of nonzero purely infinite elements. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Truncations Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta Classical
variable {x : Surreal.{u}}

def First (x y : Surreal.{u}) : Prop :=
  ∃ e ∈ Scale.active x, e.val ≠ 1 ∧ Scale.term x e = y ∧
    ∀ d ∈ Scale.active x, d.val ≠ 1 → d.val ≤ e.val

theorem first_exists (h : x ∉ Set.range real) : ∃ y, First x y := by
  let S := {e : Scale.active x | e.val.val ≠ 1}
  have ne : S.Nonempty := by
    by_contra k
    apply h
    refine ⟨Scale.coeff x unitScale,?_⟩
    apply Scale.coeff_injective
    funext d
    rw [real_coeff]
    split
    next t => rw [Scale.ext_val (unit_val.trans t)]
    next t => exact (not_ne_iff.mp fun a =>
      k ⟨⟨d,d.nonzero_iff.mp a⟩,Ne.symm t⟩).symm
  have wf := (wellFounded_lt (α := Ordinal.{u})).onFun (f := fun e : Scale.active x => (position x e).val)
  obtain ⟨e,a,b⟩ := wf.has_min S ne
  refine ⟨_,e.val,e.property,a,rfl,fun d t v => le_of_not_gt fun l => ?_⟩
  exact b ⟨d,t⟩ v ((position_lt _ _).mpr l)

theorem first_unique {y z : Surreal.{u}} (a : First x y) (b : First x z) : y = z := by
  obtain ⟨e,t,v,rfl,k⟩ := a
  obtain ⟨d,s,w,rfl,l⟩ := b
  rw [Scale.ext_val ((l e t v).antisymm (k d s w))]

theorem next_pure (p : ExpData candidate.{u}) {y : Surreal.{u}} (a : First x y) :
    PurelyInfinite (ell y) ∧ ell y ∉ Set.range real := by
  obtain ⟨e,t,v,rfl,_⟩ := a
  rw [ell,term_index t,← p.exp_log e,log_exp]
  refine ⟨p.log_pure e,?_⟩
  rintro ⟨r,k⟩
  have u := (pure_iff_trunc.mp (p.log_pure e))
  rw [← k,real_weak] at u
  apply v
  have z : p.logScale e = 0 := by rw [← k,← u]
  rw [← p.exp_log e,z,at_zero]

def Dominant (P : Branch x) : Prop :=
  First x (P.val 0) ∧ ∀ i, First (ell (P.val i)) (P.val (i+1))

theorem dominant_path (p : ExpData candidate.{u}) (h : x ∉ Set.range real) :
    ∃! P : Branch x, Dominant P := by
  let A := {z : Surreal.{u} // z ∉ Set.range real}
  let pick (a : A) := (first_exists a.property).choose
  have spec (a : A) : First a.val (pick a) := (first_exists a.property).choose_spec
  let step (a : A) : A := ⟨ell (pick a),(next_pure p (spec a)).2⟩
  let seq : ℕ → A := Nat.rec ⟨x,h⟩ (fun _ => step)
  have mem (a : A) : pick a ∈ terms a.val := by
    obtain ⟨e,t,_,b,_⟩ := spec a
    exact ⟨⟨e,t⟩,b⟩
  let P : Branch x := ⟨fun i => pick (seq i),mem (seq 0),fun i => mem (seq (i+1))⟩
  refine ⟨P,⟨spec (seq 0),fun i => spec (seq (i+1))⟩,?_⟩
  intro Q b
  apply Subtype.ext
  funext i
  induction i with
  | zero => exact first_unique b.1 (spec (seq 0))
  | succ i ih =>
    have t := b.2 i
    rw [ih] at t
    exact first_unique t (spec (seq (i+1)))

theorem leader (p : ExpData candidate.{u}) {P : Branch x} (h : Dominant P) (i : ℕ) :
    ∃ e ∈ Scale.active (ell (P.val i)), Scale.term (ell (P.val i)) e = P.val (i+1) ∧
      ∀ d ∈ Scale.active (ell (P.val i)), d.val ≤ e.val := by
  have a : PurelyInfinite (ell (P.val i)) := by
    cases i with
    | zero => exact (next_pure p h.1).1
    | succ i => exact (next_pure p (h.2 i)).1
  obtain ⟨e,t,_,k,b⟩ := h.2 i
  exact ⟨e,t,k,fun d s => b d s (pure_iff.mp a d s).ne'⟩

theorem first_iff (p : ExpData candidate.{u}) {y : Surreal.{u}} :
    First x y ↔ y ∈ terms x ∧ ell y ≠ 0 ∧
      ∀ z ∈ terms x, ell z ≠ 0 → ell z ≤ ell y := by
  have eq (e : Scale.{u}) (t : e ∈ Scale.active x) :
      ell (Scale.term x e) = p.logScale e := by
    rw [ell,term_index t,← p.exp_log e,log_exp]
  have ne (e : Scale.{u}) (t : e ∈ Scale.active x) :
      ell (Scale.term x e) ≠ 0 ↔ e.val ≠ 1 := by
    rw [eq e t,← p.log_unit,Ne,Ne,p.log_injective.eq_iff]
    exact not_congr ⟨fun a => a ▸ unit_val,fun b => Scale.ext_val (b.trans unit_val.symm)⟩
  constructor
  · rintro ⟨e,t,v,rfl,b⟩
    refine ⟨⟨⟨e,t⟩,rfl⟩,(ne _ t).mpr v,?_⟩
    rintro _ ⟨⟨d,s⟩,rfl⟩ k
    exact le_of_not_gt (by
      rw [eq e t,eq d s,gt_iff_lt,p.log_lt]
      exact not_lt.mpr (b d s ((ne _ s).mp k)))
  · rintro ⟨⟨⟨e,t⟩,rfl⟩,v,b⟩
    refine ⟨e,t,(ne _ t).mp v,rfl,fun d s k => ?_⟩
    have l := b _ ⟨⟨d,s⟩,rfl⟩ ((ne _ s).mpr k)
    rw [eq e t,eq d s,← not_lt,p.log_lt] at l
    exact le_of_not_gt l

end Dissertation.Phase2.Paths
