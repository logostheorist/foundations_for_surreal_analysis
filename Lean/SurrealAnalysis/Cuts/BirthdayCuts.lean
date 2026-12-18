import SurrealAnalysis.Cuts.Simplicity

/-! Construction from sets, including the empty, successor and limit stages. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

open SetTheory Ordinal
open Dissertation.B060 (length_eq_numericBirthday)
def Separated (A : Sides.{u}) := ∀ l ∈ A.L, ∀ r ∈ A.R, l < r

theorem separated (h : Between A x) : Separated A :=
  fun l hl r hr => (h.1 l hl).trans (h.2 r hr)

theorem small_value (s : Separated A) [Small.{u} A.L] [Small.{u} A.R] :
    ∃! x, Presents A x := by
  let e := equivShrink.{u} A.L
  let d := equivShrink.{u} A.R
  choose a ha _ using fun i => length_eq_numericBirthday (e.symm i).val
  choose b hb _ using fun j => length_eq_numericBirthday (d.symm j).val
  let p : PGame.{u} := ⟨Shrink.{u} A.L,Shrink.{u} A.R,fun i => (a i).val,fun j => (b j).val⟩
  have hp : p.Numeric := by
    refine PGame.Numeric.mk (x := p) (fun i j => ?_) (fun i => (a i).property)
      (fun j => (b j).property)
    have h := s _ (e.symm i).property _ (d.symm j).property
    rw [← ha,← hb] at h
    exact h
  refine exists_value ⟨Surreal.mk p hp,?_,?_⟩
  · intro l hl
    have h := Surreal.mk_moveLeft_lt_mk hp (e ⟨l,hl⟩)
    rw [← show (e.symm (e ⟨l,hl⟩)).val = l by simp,← ha]
    exact h
  · intro r hr
    have h := Surreal.mk_lt_mk_moveRight hp (d ⟨r,hr⟩)
    rw [← show (d.symm (d ⟨r,hr⟩)).val = r by simp,← hb]
    exact h

def splitAt (T : Ordinal.{u}) (x : Surreal.{u}) : Sides.{u} :=
  ⟨{y | length y < T ∧ y < x},{y | length y < T ∧ x < y}⟩

theorem split_value {T : Ordinal.{u}} (h : length x ≤ T) :
    Presents (splitAt T x) x := by
  apply output_test.mpr
  exact ⟨⟨fun _ hl => hl.2,fun _ hr => hr.2⟩,
    fun l hl => ⟨l,⟨(prior_shorter hl.1).trans_le h,hl.2⟩,le_rfl⟩,
    fun r hr => ⟨r,⟨(prior_shorter hr.1).trans_le h,hr.2⟩,le_rfl⟩⟩

theorem birthday_cone : Between (splitAt (length x) x) y ↔ Extends x y :=
  timely (split_value le_rfl) ⟨fun _ h => h.1,fun _ h => h.1⟩

theorem contraction : (∀ T ≥ length x, Between (splitAt T x) y) ↔ y = x := by
  constructor
  · intro h
    have e := h (max (length x) (length y + 1)) (le_max_left _ _)
    have d : length y < max (length x) (length y + 1) :=
      (Order.lt_succ _).trans_le (le_max_right _ _)
    rcases lt_trichotomy y x with l|eq|l
    · exact (lt_irrefl y (e.1 y ⟨d,l⟩)).elim
    · exact eq
    · exact (lt_irrefl y (e.2 y ⟨d,l⟩)).elim
  · rintro rfl T h
    exact (split_value h).1

/-- Smallness in universe u, although the ambient quotient lives one level up. -/
theorem stage_small (S : Set Surreal.{u}) (T : Ordinal.{u}) (h : ∀ x ∈ S, length x < T) :
    Small.{u} S := by
  let code := fun x : S => fun i : T.toType => (word x.val).sym (typein (α := T.toType) (· < ·) i)
  apply small_of_injective (f := code)
  intro x y e
  have eq (i : Ordinal.{u}) : (word x.val).sym i = (word y.val).sym i := by
    rcases lt_or_ge i T with l|l
    · obtain ⟨j,rfl⟩ := typein_surj (α := T.toType) (· < ·)
        (show i < type (α := T.toType) (· < ·) by rw [type_toType]; exact l)
      exact congrFun e j
    · simp only [Dissertation.B045.Word.sym, word,
        if_neg (not_lt.mpr ((h _ x.property).le.trans l)),
        if_neg (not_lt.mpr ((h _ y.property).le.trans l))]
  apply Subtype.ext
  rcases lt_trichotomy x.val y.val with l|r|l
  · obtain ⟨i,_,lt⟩ := ordered l
    exact (lt.ne (eq i)).elim
  · exact r
  · obtain ⟨i,_,lt⟩ := ordered l
    exact (lt.ne (eq i).symm).elim

def SectionAt (T : Ordinal.{u}) (A : Sides.{u}) :=
  Separated A ∧ ∀ t, t ∈ A.L ∨ t ∈ A.R ↔ length t < T

theorem section_iff (T : Ordinal.{u}) :
    SectionAt T A ↔ ∃! x, length x = T ∧ A = splitAt T x := by
  constructor
  · rintro ⟨s,h⟩
    have l : ∀ a ∈ A.L, length a < T := fun a ha => (h a).mp (.inl ha)
    have r : ∀ a ∈ A.R, length a < T := fun a ha => (h a).mp (.inr ha)
    letI := stage_small A.L T l
    letI := stage_small A.R T r
    obtain ⟨x,p,_⟩ := small_value s
    have low : T ≤ length x := by
      apply le_of_not_gt
      intro e
      exact ((h x).mpr e).elim (fun a => lt_irrefl x (p.1.1 x a))
        (fun a => lt_irrefl x (p.1.2 x a))
    let uL := (equivShrink.{u} A.L).symm
    let uR := (equivShrink.{u} A.R).symm
    have high := birth_of_simplest (fun i => (uL i).val) (fun i => (uR i).val) x
      (fun i j => s _ (uL i).property _ (uR j).property) (by
        intro t ht kt
        apply p.2
        constructor
        · intro a ha
          obtain ⟨i,hi⟩ := uL.surjective ⟨a,ha⟩
          simpa only [hi] using ht i
        · intro a ha
          obtain ⟨i,hi⟩ := uR.surjective ⟨a,ha⟩
          simpa only [hi] using kt i) T
      (fun i => l _ (uL i).property) (fun i => r _ (uR i).property)
    have eL : A.L = (splitAt T x).L := by
      ext t
      exact ⟨fun a => ⟨l t a,p.1.1 t a⟩,fun a =>
        ((h t).mpr a.1).resolve_right (fun b => a.2.not_le (p.1.2 t b).le)⟩
    have eR : A.R = (splitAt T x).R := by
      ext t
      exact ⟨fun a => ⟨r t a,p.1.2 t a⟩,fun a =>
        ((h t).mpr a.1).resolve_left (fun b => a.2.not_le (p.1.1 t b).le)⟩
    refine ⟨x,⟨high.antisymm low,congrArg₂ Sides.mk eL eR⟩,?_⟩
    rintro y ⟨ey,ea⟩
    exact unique_value (ea.symm ▸ split_value ey.le : Presents A y) p
  · rintro ⟨x,⟨e,rfl⟩,_⟩
    refine ⟨separated (split_value e.le).1,fun t => ⟨fun a => a.elim And.left And.left,?_⟩⟩
    intro d
    exact (lt_or_gt_of_ne (show t ≠ x from fun h => d.ne ((congrArg length h).trans e))).imp
      (fun l => ⟨d,l⟩) (fun r => ⟨d,r⟩)

end Dissertation.B025
