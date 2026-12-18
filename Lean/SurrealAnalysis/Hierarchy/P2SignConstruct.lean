import SurrealAnalysis.Hierarchy.P2SignAbsorption

/-! Canonical recursion at a single positive level. The recursive value
is the §3.1 constructor. Its order and cut obligations follow by birthday
induction and comparison through a common ancestor. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

open Compounds
variable {I : Type u} {G : I → Unary.{u}} {f : Unary.{u}}
variable {x y : Surreal.{u}}

def nextMap (G : I → Unary.{u}) (x : Surreal.{u}) :=
  Syntax.construct (stock G) (rule I) (fun _ => x)

theorem next_lift (G : I → Unary.{u}) :
    Syntax.construct (stock G) (rule I) = liftOne (nextMap G) := by
  funext x
  apply congrArg (Syntax.construct (stock G) (rule I))
  funext i
  exact congrArg x (Fin.eq_zero i)

theorem next_presents (h : Dissertation.B025.Separated (cut G (nextMap G) (canonical x))) :
    Presents (cut G (nextMap G) (canonical x)) (nextMap G x) := by
  let a : Inputs.{u} 1 := fun _ => x
  have k := rule_output G (nextMap G) (Eval.canonical_input a)
  have t := Syntax.construction (stock G) (rule I) a
  rw [next_lift, Syntax.Rule.cut,k] at t
  obtain ⟨y,p,_⟩ := Eval.output_exists ((rule I).eval (stock G) (liftOne (nextMap G)))
    (Eval.canonical_input a) (k.symm ▸ h)
  rw [k] at p
  change nextMap G x = _ at t
  have e := t.trans (Syntax.read_eq p)
  exact e.symm ▸ p

def Good (G : I → Unary.{u}) (f : Unary.{u}) (x : Surreal.{u}) :=
  Presents (cut G f (canonical x)) (f x) ∧ Common G (f x)

variable (s : System G)
include s

theorem local_lt (h : x < y) (p : Prior x y ∨ Prior y x)
    (hx : Good G f x) (hy : Good G f y) : f x < f y := by
  rcases p with p|p
  · exact (double_lt (s.pow hx.2).pos).trans (hy.1.1.1 _
      ⟨[],_,.inr ⟨x,⟨p,h⟩,rfl⟩,rfl⟩)
  exact (hx.1.1.2 _ ⟨[],_,⟨y,⟨p,h⟩,rfl⟩,rfl⟩).trans (half_lt (s.pow hy.2).pos)

theorem compare_good (h : x < y) (hx : Good G f x) (hy : Good G f y)
    (prior : ∀ z, Prior z x → Good G f z) : f x < f y := by
  by_cases p : Prior x y ∨ Prior y x
  · exact local_lt s h p hx hy
  obtain ⟨z,q,r,l|l⟩ := (lexicographic x y).mp
    ⟨h.ne,fun a => p (.inl a),fun a => p (.inr a)⟩
  · have hz := prior z q
    exact (local_lt s l.1 (.inr q) hx hz).trans (local_lt s l.2 (.inl r) hz hy)
  exact False.elim (h.asymm (l.1.trans l.2))

theorem next_good (x : Surreal.{u}) : Good G (nextMap G) x := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    have earlier : Earlier G (nextMap G) (canonical x) := by
      refine ⟨fun _ h => (ih _ (prior_shorter h.1)).2,fun _ h => (ih _ (prior_shorter h.1)).2,?_⟩
      intro y l z r
      exact compare_good s (l.2.trans r.2) (ih y (prior_shorter l.1)) (ih z (prior_shorter r.1))
        (fun t h => ih t ((prior_shorter h).trans (prior_shorter l.1)))
    have p := next_presents (cut_separated s earlier)
    exact ⟨p,common_of_presented s earlier p⟩

theorem next_strict : StrictMono (nextMap G) :=
  fun x y h => compare_good s h (next_good s x) (next_good s y) (fun z _ => next_good s z)

theorem next_uniform {A : Sides.{u}} (h : Presents A x) :
    Presents (cut G (nextMap G) A) (nextMap G x) :=
  uniform s.mono (next_strict s) (fun _ => s.om (next_good s _).2)
    (next_good s _).2 (next_good s _).1 h

theorem next_regular : Regular (nextMap G) (spread G {0}) :=
  s.regular_next (next_strict s) (fun x => (next_good s x).2) (fun _ _ => next_uniform s)

end Dissertation.Phase2.Signs.Veblen
