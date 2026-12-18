import SurrealAnalysis.Cuts.Closure

/-! Extended values retain all exhaustive sections. Endpoint identification
for the ordinary Dedekind completion is a separate operation. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

def Exhaustive (A : Sides.{u}) := ∀ t, t ∈ A.L ∨ t ∈ A.R

theorem empty_iff : (¬ ∃ x, Between A x) ↔ Exhaustive (close A) :=
  ⟨fun h t => outside.mp (fun b => h ⟨t,b⟩),fun e ⟨t,b⟩ => outside.mpr (e t) b⟩

theorem section_fixed (s : Separated A) (e : Exhaustive A) : close A = A := by
  apply sides_ext
  · intro t
    refine ⟨?_,fun h => ⟨t,h,le_rfl⟩⟩
    rintro ⟨l,hl,d⟩
    exact (e t).resolve_right fun h => (s _ hl _ h).not_le d
  · intro t
    refine ⟨?_,fun h => ⟨t,h,le_rfl⟩⟩
    rintro ⟨r,hr,d⟩
    exact (e t).resolve_left fun h => (s _ h _ hr).not_le d

inductive Result where
  | num (x : Surreal.{u})
  | boundary (s : Sides.{u}) (sep : Separated s) (covers : Exhaustive s)

def reprSide : Result.{u} → Sides.{u}
  | .num a => strict a
  | .boundary c _ _ => c

def IsBoundary : Result.{u} → Prop
  | .num _ => False
  | .boundary _ _ _ => True

theorem repr_sep (r : Result.{u}) : Separated (reprSide r) := by
  cases r with
  | num a => exact separated (strict_value a).1
  | boundary _ h _ => exact h

open Classical in
def N (A : Sides.{u}) (s : Separated A) : Result.{u} :=
  if h : ∃ x, Between A x then .num (exists_value h).exists.choose
  else .boundary (close A) (close_sep s) (empty_iff.mp h)

def D (A : Sides.{u}) (s : Separated A) := reprSide (N A s)

variable (s : Separated A)

theorem num_iff : N A s = .num x ↔ Presents A x := by
  unfold N
  split
  next h =>
    have p := (exists_value h).exists.choose_spec
    exact ⟨fun e => (Result.num.inj e) ▸ p,fun q => congrArg Result.num (unique_value p q)⟩
  next h => exact ⟨(fun e => by cases e),fun p => (h ⟨x,p.1⟩).elim⟩

theorem boundary_iff : IsBoundary (N A s) ↔ Exhaustive (close A) := by
  rw [← empty_iff]
  unfold N
  split
  next h => exact ⟨fun f => False.elim f,fun k => (k h).elim⟩
  next h => exact ⟨fun _ => h,fun _ => trivial⟩

theorem boundary_eq (h : Exhaustive (close A)) :
    N A s = .boundary (close A) (close_sep s) h := by
  unfold N
  rw [dif_neg (empty_iff.mpr h)]

theorem section_eval (e : Exhaustive A) : N A s = .boundary A s e := by
  have k := section_fixed s e
  rw [boundary_eq s (k.symm ▸ e : Exhaustive (close A))]
  congr

theorem read_back (r : Result.{u}) : N (reprSide r) (repr_sep r) = r := by
  cases r with
  | num a => exact (num_iff _).mpr (strict_value a)
  | boundary _ h e => exact section_eval h e

/-- Interpret the strict or exhaustive representative before comparing values. -/
theorem ND : N (D A s) (repr_sep (N A s)) = N A s := read_back _

theorem D_idem : D (D A s) (repr_sep (N A s)) = D A s :=
  congrArg reprSide (ND s)

theorem N_congr (t : Separated B) (e : close A = close B) : N A s = N B t := by
  by_cases h : ∃ x, Between A x
  · obtain ⟨a,p,_⟩ := exists_value h
    have q := close_value.mpr p
    rw [e] at q
    exact ((num_iff s).mpr p).trans ((num_iff t).mpr (close_value.mp q)).symm
  · have k := empty_iff.mp h
    rw [boundary_eq s k,boundary_eq t (e ▸ k : Exhaustive (close B))]
    congr

theorem D_congr (t : Separated B) (e : close A = close B) : D A s = D B t :=
  congrArg reprSide (N_congr s t e)

theorem N_closed : N (close A) (close_sep s) = N A s :=
  N_congr _ _ (close_idem _)

theorem numeric_congr (t : Separated B) (p : Presents A x) (q : Presents B x) :
    N A s = N B t ∧ D A s = D B t := by
  have e := ((num_iff s).mpr p).trans ((num_iff t).mpr q).symm
  exact ⟨e,congrArg reprSide e⟩

/-- Exact scope of the two side equalities in numbersvgapsoperations. -/
theorem old_test : close A = D A s ↔ ∀ x y, Between A x → Between A y → x = y := by
  by_cases h : ∃ x, Between A x
  · obtain ⟨a,p,_⟩ := exists_value h
    unfold D
    rw [(num_iff s).mpr p]
    change close A = strict a ↔ _
    rw [strict_eq p.1]
    exact ⟨fun u x y hx hy => (u x hx).trans (u y hy).symm,fun u x hx => u x a hx p.1⟩
  · unfold D
    rw [boundary_eq s (empty_iff.mp h)]
    exact ⟨fun _ x _ hx _ => (h ⟨x,hx⟩).elim, fun _ => rfl⟩

theorem singleton_failure (a : Surreal.{u}) :
    let h := separated (strict_value a).1
    close (strict a) = D (strict a) h ∧ ¬ IsBoundary (N (strict a) h) := by
  intro h
  exact ⟨(old_test h).mpr fun _ _ b c => (strict_between.mp b).trans (strict_between.mp c).symm,
    fun k => empty_iff.mpr ((boundary_iff h).mp k) ⟨a,(strict_value a).1⟩⟩

end Dissertation.B025
