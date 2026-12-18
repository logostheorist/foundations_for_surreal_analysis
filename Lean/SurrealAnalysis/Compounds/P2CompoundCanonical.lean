import SurrealAnalysis.Runs.P2SignConcat
import SurrealAnalysis.Compounds.P2CompoundTests
import SurrealAnalysis.Ranks.AdditiveRank

/-! Canonical number forms indexed by the actual sets of proper sign
prefixes. The recursion is on forms, without an arbitrary length bound. -/
noncomputable section
namespace Dissertation.Phase2.Compounds
open SetTheory Ordinal
open Dissertation.SurdReview Dissertation.B060 Dissertation.B025
open Dissertation.Phase2.Signs
open scoped NaturalOps
universe u

/-- All represented moves lie on the designated side, and conversely each
value on that side occurs. This permits repeated move labels. -/
def ExactSide {I : Type u} (F : I → Surreal.{u} → Prop) (S : Set Surreal.{u}) :=
  (∀ i, ∃ t ∈ S, F i t) ∧ (∀ t ∈ S, ∃ i, F i t)

def SignForm (g : PGame.{u}) : Surreal.{u} → Prop :=
  PGame.moveRecOn g fun _ l r x => ExactSide l (canonical x).L ∧ ExactSide r (canonical x).R

theorem signForm_iff (g : PGame.{u}) (x : Surreal.{u}) :
    SignForm g x ↔
      ExactSide (fun i => SignForm (g.moveLeft i)) (canonical x).L ∧
      ExactSide (fun i => SignForm (g.moveRight i)) (canonical x).R := by
  cases g
  rfl

theorem signForm_exists (x : Surreal.{u}) : ∃ g : PGame.{u}, SignForm g x := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    let L := (canonical x).L
    let R := (canonical x).R
    haveI : Small.{u} L := stage_small L (length x) fun _ h => prior_shorter h.1
    haveI : Small.{u} R := stage_small R (length x) fun _ h => prior_shorter h.1
    let e := equivShrink.{u} L
    let d := equivShrink.{u} R
    choose l hl using fun a : L => ih a.val (prior_shorter a.property.1)
    choose r hr using fun a : R => ih a.val (prior_shorter a.property.1)
    let g : PGame.{u} := .mk (Shrink.{u} L) (Shrink.{u} R) (l ∘ e.symm) (r ∘ d.symm)
    refine ⟨g,(signForm_iff _ _).mpr ⟨⟨fun i => ?_, fun a ha => ?_⟩,
      ⟨fun j => ?_, fun b hb => ?_⟩⟩⟩
    · exact ⟨_,(e.symm i).property,hl (e.symm i)⟩
    · exact ⟨e ⟨a,ha⟩, by
        change SignForm (l (e.symm (e ⟨a,ha⟩))) a
        rw [e.symm_apply_apply]
        exact hl ⟨a,ha⟩⟩
    · exact ⟨_,(d.symm j).property,hr (d.symm j)⟩
    · exact ⟨d ⟨b,hb⟩, by
        change SignForm (r (d.symm (d ⟨b,hb⟩))) b
        rw [d.symm_apply_apply]
        exact hr ⟨b,hb⟩⟩

theorem signForm_correct {g : PGame.{u}} {x : Surreal.{u}} (h : SignForm g x) :
    ∃ n : g.Numeric, Surreal.mk g n = x ∧ g.birthday = length x := by
  induction g using PGame.moveRecOn generalizing x with
  | _ g l r =>
    obtain ⟨left,right⟩ := (signForm_iff _ _).mp h
    choose a ha ea using left.1
    choose b hb eb using right.1
    choose ln leq lb using fun i => l i (ea i)
    choose rn req rb using fun j => r j (eb j)
    have n : g.Numeric := by
      refine .mk (fun i j => ?_) ln rn
      have lt := (ha i).2.trans (hb j).2
      rw [← leq i,← req j] at lt
      exact lt
    have bd : g.birthday ≤ length x := by
      apply le_of_not_gt
      intro h
      rcases PGame.lt_birthday_iff.mp h with ⟨i,hi⟩|⟨j,hj⟩
      · exact (prior_shorter (ha i).1).not_le (hi.trans_eq (lb i))
      · exact (prior_shorter (hb j).1).not_le (hj.trans_eq (rb j))
    have bx : Between (canonical x) (Surreal.mk g n) := by
      constructor
      · intro z hz
        obtain ⟨i,hi⟩ := left.2 z hz
        obtain ⟨m,em,_⟩ := l i hi
        rw [← em]
        exact Surreal.mk_moveLeft_lt_mk n i
      · intro z hz
        obtain ⟨j,hj⟩ := right.2 z hz
        obtain ⟨m,em,_⟩ := r j hj
        rw [← em]
        exact Surreal.mk_lt_mk_moveRight n j
    have low := (canonical_presents x).2 _ bx
    have up : length (Surreal.mk g n) ≤ g.birthday :=
      csInf_le' (s := numericBirthdays _) ⟨⟨g,n⟩,rfl,rfl⟩
    have hp : Presents (canonical x) (Surreal.mk g n) :=
      ⟨bx,fun z hz => (up.trans bd).trans ((canonical_presents x).2 z hz)⟩
    exact ⟨n,unique_value hp (canonical_presents x),bd.antisymm (low.trans up)⟩

theorem selective_length (x y : PGame.{u}) (nx : x.Numeric) (ny : y.Numeric) :
    length (Surreal.mk (sel x y) (selective_sum x y nx ny).1) ≤
      length (Surreal.mk x nx) ♯ length (Surreal.mk y ny) := by
  rw [selective_value]
  exact length_add_le _ _

end Dissertation.Phase2.Compounds
