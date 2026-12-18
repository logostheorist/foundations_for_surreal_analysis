import SurrealAnalysis.Trees.P2SignSequence
import SurrealAnalysis.Compounds.P2CompoundProduct
import SurrealAnalysis.Ordinals.OmegaExamples
import SurrealAnalysis.Adjunction.GeneticSyntax

/-! §3.1. The relative order, fixed evaluated options, and the three
inequality tests without fixed evaluated options. -/
noncomputable section
universe u v

namespace Dissertation.Phase2.Compounds
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.CutReview

def Relative {α : Type v} (f g : α → Surreal.{u}) :=
  ∀ x, f x ≠ g x → Prior (f x) (g x)

theorem relative_of_between {α : Type v} {f g : α → Surreal.{u}} {cut : α → Sides}
    (p : ∀ x, Presents (cut x) (f x)) (q : ∀ x, Between (cut x) (g x)) :
    Relative f g :=
  fun x ne => ⟨Dissertation.B025.simplest (p x) (q x), ne⟩

theorem fails_relative {α : Type v} {f g : α → Surreal.{u}} {x : α}
    (h : Prior (g x) (f x)) : ¬Relative f g :=
  fun rel => lt_asymm (prior_shorter h) (prior_shorter (rel x h.2.symm))

def Increasing (g : Surreal.{u} → Surreal.{u} → Surreal.{u}) :=
  (∀ y, StrictMono (fun x => g x y)) ∧ (∀ x, StrictMono (g x))

def Rectangles (g : Surreal.{u} → Surreal.{u} → Surreal.{u}) :=
  ∀ ⦃a x b y⦄, a < x → b < y → g a y + g x b < g x y + g a b

def Growth (g : Surreal.{u} → Surreal.{u}) :=
  ∀ ⦃a b⦄, a < b → ∀ n : ℕ, g a * n < g b

def binary (g : Surreal.{u} → Surreal.{u} → Surreal.{u}) : Op 2 := fun x => g (x 0) (x 1)

theorem add_shift :
    Admitted (binary fun x y : Surreal.{u} => x+y-1) ∧
    Increasing (fun x y : Surreal.{u} => x+y-1) ∧
    ¬Relative (binary (· + ·)) (binary fun x y : Surreal.{u} => x+y-1) := by
  refine ⟨⟨.sub (.add (.coord 0) (.coord 1)) (.literal 1)⟩,⟨?_,?_⟩,?_⟩
  · exact fun y _ _ h => sub_lt_sub_right (add_lt_add_right h y) 1
  · exact fun x _ _ h => sub_lt_sub_right (add_lt_add_left h x) 1
  · apply fails_relative (x := ![1,0])
    change Prior (1+0-1 : Surreal.{u}) (1+0)
    rw [add_zero,sub_self]
    exact ⟨Signs.zero_prefix _,zero_ne_one⟩

theorem mul_shift :
    Admitted (binary fun x y : Surreal.{u} => x*y-1) ∧
    Rectangles (fun x y : Surreal.{u} => x*y-1) ∧
    ¬Relative (binary (· * ·)) (binary fun x y : Surreal.{u} => x*y-1) := by
  refine ⟨⟨.sub (.mul (.coord 0) (.coord 1)) (.literal 1)⟩,?_,?_⟩
  · intro a x b y h k
    have u : x*b-1-(a*b-1) < x*y-1-(a*y-1) := by
      rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
      exact difference_product h k
    rw [lt_sub_iff_add_lt,sub_add_eq_add_sub,sub_lt_iff_lt_add] at u
    rw [add_comm]
    exact u
  · apply fails_relative (x := ![1,1])
    change Prior (1*1-1 : Surreal.{u}) (1*1)
    rw [mul_one,sub_self]
    exact ⟨Signs.zero_prefix _,zero_ne_one⟩

theorem omega_growth : Growth omegaMap.{u} := by
  intro a b h n
  let d := (onto a).choose
  let e := (onto b).choose
  have l : d.val < e.val := om_strict h
  by_contra! k
  apply Scale.smaller l
  refine ⟨n,?_⟩
  rw [abs_of_pos e.pos,abs_of_pos d.pos,mul_comm]
  exact k

theorem omega_shift :
    Growth (fun x : Surreal.{u} => omegaMap (x-1)) ∧
    ¬Relative omegaMap (fun x : Surreal.{u} => omegaMap (x-1)) := by
  refine ⟨fun _ _ h => omega_growth (sub_lt_sub_right h 1), ?_⟩
  apply fails_relative (x := 1)
  change Prior (omegaMap (1-1 : Surreal.{u})) (omegaMap 1)
  rw [sub_self]
  exact om_prior ⟨Signs.zero_prefix _,zero_ne_one⟩

theorem omega_shift_admitted (h : Admitted fun x : Inputs.{u} 1 => omegaMap (x 0)) :
    Admitted fun x : Inputs.{u} 1 => omegaMap (x 0 - 1) := by
  exact ⟨.comp (a := fun _ x => x 0 - 1) h.some (fun _ => .sub (.coord 0) (.literal 1))⟩

end Dissertation.Phase2.Compounds
