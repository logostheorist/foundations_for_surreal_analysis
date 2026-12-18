import SurrealAnalysis.Hierarchy.P2SignMonomials

/-! A longer left or right word still respects the opposite bound.
Earlier maps carry these cuts to mutually cofinal cuts. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

variable {I : Type u} {G : I → Unary.{u}} {f : Unary.{u}}
variable {x y : Surreal.{u}} {A : Sides.{u}}

structure Earlier (G : I → Unary.{u}) (f : Unary.{u}) (A : Sides.{u}) : Prop where
  l : ∀ a ∈ A.L, Common G (f a)
  r : ∀ b ∈ A.R, Common G (f b)
  lt : ∀ a ∈ A.L, ∀ b ∈ A.R, f a < f b

variable (s : System G) (h : Earlier G f A)
include s h

theorem word_separation {l r} (p : l ∈ lefts f A) (q : r ∈ rights f A)
    (w v : List I) : word G w l < word G v r := by
  obtain ⟨y,hy,rfl⟩ := q
  have b := h.r y hy
  have upper : l < f y / 2 := by
    rcases p with rfl|⟨x,hx,rfl⟩
    · exact half_pos (s.pow b).pos
    exact (s.pow (h.l _ hx)).gap (s.pow b) (h.lt _ hx _ hy)
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact upper
    | cons i v =>
      have power := s.power i (word G v (f y / 2))
      rcases p with rfl|⟨x,hx,rfl⟩
      · exact power.pos
      have a := h.l x hx
      have low := (s.pow a).half (s.pow b) (h.lt _ hx _ hy)
      exact (s.pow a).twice power ((word_fixed a (i::v)).symm.trans_lt
        (word_strict s.mono (i::v) low))
  | cons i w ih =>
    induction v with
    | nil =>
      have low := upper.trans (half_lt (s.pow b).pos)
      exact (s.power i (word G w l)).half (s.pow b)
        ((word_strict s.mono (i::w) low).trans_eq (word_fixed b (i::w)))
    | cons j v iv =>
      rcases s.pair i j with e|e|e
      · subst j
        exact s.mono i (ih v)
      · exact (s.mono i (ih (j::v))).trans_eq (e _)
      exact (e _).symm.trans_lt (s.mono j iv)

theorem cut_separated : Dissertation.B025.Separated (cut G f A) := by
  rintro _ ⟨w,l,p,rfl⟩ _ ⟨v,r,q,rfl⟩
  exact word_separation s h p q w v

theorem cut_open : OpenEnds (cut G f A) := by
  obtain ⟨i,_⟩ := s.omega
  constructor
  · rintro _ ⟨w,z,l,rfl⟩
    refine ⟨_,⟨w ++ [i],z,l,rfl⟩,?_⟩
    have grow : z < G i z := by
      rcases l with rfl|⟨x,p,rfl⟩
      · exact (s.power i 0).pos
      exact s.double (h.l x p) _
    induction w with
    | nil => exact grow
    | cons j w ih => exact s.mono j ih
  rintro _ ⟨w,z,⟨x,p,rfl⟩,rfl⟩
  refine ⟨_,⟨w ++ [i],_,⟨x,p,rfl⟩,rfl⟩,?_⟩
  induction w with
  | nil => exact s.half (h.r _ p) i
  | cons j w ih => exact s.mono j ih

theorem absorbs (i : I) (C : Set Surreal.{u}) :
    Dominates (liftCut C (G i) (cut G f A)) (cut G f A) := by
  constructor
  · rintro _ ⟨w,l,p,rfl⟩
    suffices v : ∃ z ∈ (cut G f A).L, word G w l ≤ G i z by
      obtain ⟨z,hz,g⟩ := v
      exact ⟨_,.inr ⟨_,hz,rfl⟩,g⟩
    induction w with
    | nil =>
      refine ⟨_,⟨[],l,p,rfl⟩,?_⟩
      rcases p with rfl|⟨x,q,rfl⟩
      · exact (s.power i _).pos.le
      exact (s.double (h.l _ q) i).le
    | cons j w ih =>
      rcases s.pair i j with e|e|e
      · subst j
        exact ⟨_,⟨w,l,p,rfl⟩,le_rfl⟩
      · exact ⟨_,⟨j::w,l,p,rfl⟩,(e _).ge⟩
      obtain ⟨z,hz,hz'⟩ := ih
      exact ⟨_,hz,(s.mono j).monotone hz' |>.trans_eq (e _)⟩
  rintro _ ⟨w,l,p,rfl⟩
  induction w with
  | nil =>
    refine ⟨_,⟨_,⟨[],l,p,rfl⟩,rfl⟩,?_⟩
    obtain ⟨x,q,rfl⟩ := p
    exact (s.half (h.r _ q) i).le
  | cons j w ih =>
    rcases s.pair i j with e|e|e
    · subst j
      exact ⟨_,⟨_,⟨w,l,p,rfl⟩,rfl⟩,le_rfl⟩
    · exact ⟨_,⟨_,⟨j::w,l,p,rfl⟩,rfl⟩,(e _).le⟩
    obtain ⟨_,⟨t,ht,rfl⟩,hz⟩ := ih
    exact ⟨_,⟨_,ht,rfl⟩,(e _).ge.trans ((s.mono j).monotone hz)⟩

theorem common_of_presented (p : Presents (cut G f A) x) : Common G x := by
  intro i
  obtain ⟨C,c,u⟩ := s.regular i
  have z := u p (cut_open s h)
  apply unique_value z
  apply cofinal_value p (absorbs s h i C)
  constructor
  · rintro _ (l|⟨_,⟨w,t,q,rfl⟩,rfl⟩)
    · obtain ⟨w,_,rfl,rfl⟩ := c l
      exact p.1.1 _ ⟨w,0,.inl rfl,rfl⟩
    exact p.1.1 _ ⟨i::w,t,q,rfl⟩
  rintro _ ⟨_,⟨w,t,q,rfl⟩,rfl⟩
  exact p.1.2 _ ⟨i::w,t,q,rfl⟩

end Dissertation.Phase2.Signs.Veblen
