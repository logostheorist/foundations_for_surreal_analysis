import SurrealAnalysis.Hierarchy.P2SignBase

/-! Separation and fixedness with arbitrary two-sided initial data. -/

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

structure Earlier (G : I → Unary.{u}) (f : Unary.{u}) (A : Sides.{u}) : Prop where
  l : ∀ a ∈ A.L, Common G (f a)
  r : ∀ b ∈ A.R, Common G (f b)
  lt : ∀ a ∈ A.L, ∀ b ∈ A.R, f a < f b

variable (s : System B G) (h : Earlier G f A)
include s h
variable {l r : Surreal.{u}}

theorem grow (p : l ∈ lefts f B A) (i : I) : l < G i l := by
  rcases p with p|⟨x,t,rfl⟩
  · exact (s.bounded i _).1 _ p
  exact s.double (h.l _ t) _

theorem shrink (q : r ∈ rights f B A) (i : I) : G i r < r := by
  rcases q with q|⟨x,t,rfl⟩
  · exact (s.bounded i _).2 _ q
  exact s.half (h.r _ t) _

theorem basic (p : l ∈ lefts f B A) (q : r ∈ rights f B A) : l < r := by
  obtain ⟨i⟩ := s.inhabited
  rcases p with p|⟨x,t,rfl⟩
  · exact ((s.bounded i r).1 _ p).trans (shrink s h q i)
  rcases q with q|⟨y,u,rfl⟩
  · exact (s.double (h.l _ t) i).trans ((s.bounded i _).2 _ q)
  exact (s.pow (h.l _ t)).gap (s.pow (h.r _ u)) (h.lt x t y u)

theorem word_separation (p : l ∈ lefts f B A) (q : r ∈ rights f B A)
    (w v : List I) : word G w l < word G v r := by
  have upper := basic s h p q
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact upper
    | cons i v =>
      rcases p with p|⟨x,t,rfl⟩
      · exact (s.bounded i _).1 _ p
      have a := h.l x t
      have low := (double_lt (s.pow a).pos).trans upper
      exact (s.pow a).twice (s.power i _) ((word_fixed a (i::v)).symm.trans_lt
        (word_strict s.mono (i::v) low))
  | cons i w ih =>
    induction v with
    | nil =>
      rcases q with q|⟨y,u,rfl⟩
      · exact (s.bounded i _).2 _ q
      have b := h.r y u
      have low := upper.trans (half_lt (s.pow b).pos)
      exact (s.power i (word G w l)).half (s.pow b)
        ((word_strict s.mono (i::w) low).trans_eq (word_fixed b (i::w)))
    | cons j v iv =>
      rcases s.pair i j with e|e|e
      · subst j
        exact s.mono i (ih v)
      · exact (s.mono i (ih (j::v))).trans_eq (e _)
      exact (e _).symm.trans_lt (s.mono j iv)

theorem cut_separated : Separated (cut G f B A) := by
  rintro _ ⟨w,l,p,rfl⟩ _ ⟨v,r,q,rfl⟩
  exact word_separation s h p q w v

theorem cut_open : OpenEnds (cut G f B A) := by
  obtain ⟨i⟩ := s.inhabited
  constructor
  · rintro _ ⟨w,z,l,rfl⟩
    refine ⟨_,⟨w ++ [i],z,l,rfl⟩,?_⟩
    induction w with
    | nil => exact grow s h l i
    | cons j w ih => exact s.mono j ih
  rintro _ ⟨w,z,l,rfl⟩
  refine ⟨_,⟨w ++ [i],z,l,rfl⟩,?_⟩
  induction w with
  | nil => exact shrink s h l i
  | cons j w ih => exact s.mono j ih

theorem absorbs (i : I) (C : Sides.{u}) :
    Dominates (act C (G i) (cut G f B A)) (cut G f B A) := by
  constructor
  · rintro _ ⟨w,l,p,rfl⟩
    suffices v : ∃ z ∈ (cut G f B A).L, word G w l ≤ G i z by
      obtain ⟨z,hz,g⟩ := v
      exact ⟨_,.inr ⟨_,hz,rfl⟩,g⟩
    induction w with
    | nil => exact ⟨_,⟨[],l,p,rfl⟩,(grow s h p i).le⟩
    | cons j w ih =>
      rcases s.pair i j with e|e|e
      · subst j
        exact ⟨_,⟨w,l,p,rfl⟩,le_rfl⟩
      · exact ⟨_,⟨j::w,l,p,rfl⟩,(e _).ge⟩
      obtain ⟨z,hz,hz'⟩ := ih
      exact ⟨_,hz,((s.mono j).monotone hz').trans_eq (e _)⟩
  rintro _ ⟨w,l,p,rfl⟩
  suffices v : ∃ z ∈ (cut G f B A).R, G i z ≤ word G w l by
    obtain ⟨z,hz,g⟩ := v
    exact ⟨_,.inr ⟨_,hz,rfl⟩,g⟩
  induction w with
  | nil => exact ⟨_,⟨[],l,p,rfl⟩,(shrink s h p i).le⟩
  | cons j w ih =>
    rcases s.pair i j with e|e|e
    · subst j
      exact ⟨_,⟨w,l,p,rfl⟩,le_rfl⟩
    · exact ⟨_,⟨j::w,l,p,rfl⟩,(e _).le⟩
    obtain ⟨t,ht,hz⟩ := ih
    exact ⟨_,ht,(e _).ge.trans ((s.mono j).monotone hz)⟩

theorem common_of_presented (sm : SmallSides A) (p : Presents (cut G f B A) x) :
    Common G x := by
  intro i
  obtain ⟨C,c,u⟩ := s.regular i
  have z := u (cut_small G f s.small sm) p (cut_open s h)
  apply unique_value z
  apply cofinal_value p (absorbs s h i C)
  constructor
  · rintro _ (l|⟨_,⟨w,t,q,rfl⟩,rfl⟩)
    · obtain ⟨w,t,q,rfl⟩ := c.1 l
      exact p.1.1 _ ⟨w,t,.inl q,rfl⟩
    exact p.1.1 _ ⟨i::w,t,q,rfl⟩
  rintro _ (l|⟨_,⟨w,t,q,rfl⟩,rfl⟩)
  · obtain ⟨w,t,q,rfl⟩ := c.2 l
    exact p.1.2 _ ⟨w,t,.inl q,rfl⟩
  exact p.1.2 _ ⟨i::w,t,q,rfl⟩

end Dissertation.Phase2.Signs.General
