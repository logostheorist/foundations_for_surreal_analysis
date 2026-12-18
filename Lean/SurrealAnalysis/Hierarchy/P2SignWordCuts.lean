import SurrealAnalysis.RecursiveBounds.P2SignDirect
import SurrealAnalysis.Passing.Passing

/-! Positive stages of the surreal Veblen construction. Words run over
small names for earlier indices. Constant and recursive Left terms are
independent, including when the input has no Left options. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

variable {I : Type u} (G : I → Unary.{u}) (f : Unary.{u})

def word : List I → Unary.{u}
  | [] => id
  | i :: w => G i ∘ word w

def lefts (A : Sides.{u}) := insert (0 : Surreal.{u}) ((fun x => 2 * f x) '' A.L)
def rights (A : Sides.{u}) := (fun x => f x / 2) '' A.R

def spread (s : Set Surreal.{u}) := {z | ∃ w x, x ∈ s ∧ word G w x = z}

def cut (A : Sides.{u}) : Sides.{u} :=
  ⟨spread G (lefts f A),spread G (rights f A)⟩

variable {G f} {x y : Surreal.{u}} {A : Sides.{u}}

theorem word_strict (h : ∀ i, StrictMono (G i)) (w : List I) : StrictMono (word G w) := by
  induction w with
  | nil => exact strictMono_id
  | cons i w ih => exact (h i).comp ih

theorem word_fixed (h : ∀ i, G i x = x) (w : List I) : word G w x = x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word,Function.comp_apply,ih,h]

theorem twice_lt (hx : omegaMap x = x) (hy : omegaMap y = y) (h : x < y) : 2*x < y := by
  have t := Cuesta.omega_multiple_lt h 2
  rw [hx,hy] at t
  simpa only [Nat.cast_ofNat,mul_comm] using t

theorem lt_half (hx : omegaMap x = x) (hy : omegaMap y = y) (h : x < y) : x < y/2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : Surreal.{u}) < 2),mul_comm]
  exact twice_lt hx hy h

theorem fixed_pos (h : omegaMap x = x) : 0 < x := (Cuesta.omega_pos x).trans_eq h

theorem cut_between (strict : ∀ i, StrictMono (G i)) (mono : StrictMono f)
    (om : ∀ x, omegaMap (f x) = f x) (fixed : ∀ i, G i (f x) = f x)
    (a : Between A x) : Between (cut G f A) (f x) := by
  constructor
  · rintro _ ⟨w,z,h,rfl⟩
    apply lt_of_lt_of_eq _ (word_fixed fixed w)
    apply word_strict strict
    rcases h with rfl|⟨t,p,rfl⟩
    · exact fixed_pos (om _)
    exact twice_lt (om _) (om _) (mono (a.1 t p))
  · rintro _ ⟨w,z,⟨t,p,rfl⟩,rfl⟩
    exact (word_fixed fixed w).symm.trans_lt
      (word_strict strict w (lt_half (om _) (om _) (mono (a.2 t p))))

theorem uniform (strict : ∀ i, StrictMono (G i)) (mono : StrictMono f)
    (om : ∀ x, omegaMap (f x) = f x) (fixed : ∀ i, G i (f x) = f x)
    (base : Presents (cut G f (canonical x)) (f x))
    (a : Presents A x) : Presents (cut G f A) (f x) := by
  refine cofinal_value base ?_ (cut_between strict mono om fixed a.1)
  have d := inverse_domination a
  constructor
  · rintro _ ⟨w,z,h,rfl⟩
    rcases h with rfl|⟨t,p,rfl⟩
    · exact ⟨_,⟨w,0,.inl rfl,rfl⟩,le_rfl⟩
    obtain ⟨v,hv,k⟩ := d.1 t p
    exact ⟨_,⟨w,_,.inr ⟨v,hv,rfl⟩,rfl⟩,(word_strict strict w).monotone
      (mul_le_mul_of_nonneg_left (mono.monotone k) (by norm_num))⟩
  · rintro _ ⟨w,z,⟨t,p,rfl⟩,rfl⟩
    obtain ⟨v,hv,k⟩ := d.2 t p
    exact ⟨_,⟨w,_,⟨v,hv,rfl⟩,rfl⟩,(word_strict strict w).monotone
      (div_le_div_of_nonneg_right (mono.monotone k) (by norm_num))⟩

theorem word_closed {T : Ordinal.{u}} (h : ∀ i, Preserves (G i) T)
    (w : List I) : Preserves (word G w) T := by
  induction w with
  | nil => exact fun _ t => t
  | cons i _ ih => exact preserves_comp (h i) ih

theorem scaled_closed {T : Ordinal.{u}} (h : omega0 ^ T = T)
    (hx : length x < T) : length (2*x) < T ∧ length (x/2) < T := by
  have p : 0 < T := by rw [← h]; exact opow_pos _ omega0_pos
  have o : length (1 : Surreal.{u}) < T := by
    rw [← emb_unit,length_ordinal]
    simpa only [← Ordinal.add_one_eq_succ,zero_add] using (Facts.epsilon_limit h).succ_lt p
  have t : length (2 : Surreal.{u}) < T := by
    rw [← one_add_one_eq_two]
    exact Ranks.sum_closed h o o
  exact ⟨Facts.epsilon_mul h t hx,(Facts.fieldBounds h).div hx t (by norm_num)
    (div_mul_cancel₀ _ (by norm_num))⟩

abbrev Idx (a : Ordinal.{u}) := Shrink.{u} (Set.Iio a)
def atIndex {a : Ordinal.{u}} (i : Idx a) : Set.Iio a :=
  (equivShrink.{u} (Set.Iio a)).symm i

abbrev Maps := Ordinal.{u} → Unary.{u}
def earlier (F : Maps.{u}) (a : Ordinal.{u}) (i : Idx a) := F (atIndex i).val

structure Canonical (F : Maps.{u}) : Prop where
  base : F 0 = omegaMap
  strict : ∀ a, StrictMono (F a)
  fixed : ∀ a b, b < a → ∀ x, F b (F a x) = F a x
  rule : ∀ a, 0 < a → ∀ x, Presents (cut (earlier F a) (F a) (canonical x)) (F a x)

variable {F : Maps.{u}} {a : Ordinal.{u}}

theorem Canonical.om (k : Canonical F) (h : 0 < a) (x : Surreal.{u}) :
    omegaMap (F a x) = F a x := k.base ▸ k.fixed a 0 h x

theorem Canonical.presents (k : Canonical F) (h : 0 < a) (p : Presents A x) :
    Presents (cut (earlier F a) (F a) A) (F a x) :=
  uniform (fun _ => k.strict _) (k.strict a) (k.om h)
    (fun i => k.fixed a _ (atIndex i).property _) (k.rule a h x) p

end Dissertation.Phase2.Signs.Veblen
