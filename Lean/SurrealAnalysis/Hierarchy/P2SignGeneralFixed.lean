import SurrealAnalysis.Hierarchy.P2SignGeneralHierarchy

/-! The first positive level in iterate notation, with the two families
on each side indexed independently. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.General
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.B025 (Extends Separated stage_small small_value ehrlich canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Veblen (Power Common OpenEnds Maps Idx atIndex name decode earlier word word_strict word_fixed
  spread double_lt half_lt scaled_closed)
variable {I : Type u} {G : I → Unary.{u}} {f : Unary.{u}}
variable {x y : Surreal.{u}} {A B : Sides.{u}}


def iterates (f : Unary.{u}) (S : Set Surreal.{u}) :=
  {z | ∃ (n : ℕ) (t : Surreal.{u}), t ∈ S ∧ f^[n] t = z}

def iteratedSeeds (f : Unary.{u}) (B : Sides.{u}) : Sides.{u} :=
  ⟨iterates f B.L,iterates f B.R⟩

def iterateCut (f g : Unary.{u}) (B A : Sides.{u}) : Sides.{u} :=
  ⟨iterates f (lefts g B A),iterates f (rights g B A)⟩

theorem word_one (w : List (Idx (1 : Ordinal.{u}))) :
    word (earlier (family B f) 1) w = f^[w.length] := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [word,ih,List.length_cons,Function.iterate_succ',earlier,
      lt_one_iff_zero.mp (atIndex i).property,family_zero]

theorem spread_one (S : Set Surreal.{u}) :
    spread (earlier (family B f) 1) S = iterates f S := by
  ext z
  constructor
  · rintro ⟨w,t,l,rfl⟩
    exact ⟨w.length,t,l,by rw [word_one]⟩
  rintro ⟨n,t,l,rfl⟩
  exact ⟨List.replicate n (name 0 zero_lt_one),t,l,by rw [word_one,List.length_replicate]⟩

theorem fixed_point (p : Base f B) :
    ∃ g : Unary.{u}, (∀ ⦃A x⦄, Presents A x → Presents (iterateCut f g B A) (g x)) ∧
      Set.range g = Function.fixedPoints f ∧ Base g (iteratedSeeds f B) := by
  refine ⟨family B f 1,?_,?_,?_⟩
  · intro T t q
    have h := family_rule p zero_lt_one q
    rw [cut,spread_one,spread_one] at h
    exact h
  · rw [range_family p zero_lt_one]
    ext z
    simp only [Set.mem_iInter,Function.mem_fixedPoints_iff]
    exact ⟨fun h => by simpa only [family_zero] using h 0 zero_lt_one,
      fun h b l => by rw [lt_one_iff_zero.mp l,family_zero]; exact h⟩
  have h := (levels p 1).condition
  rw [seed,spread_one,spread_one] at h
  exact h

end Dissertation.Phase2.Signs.General
