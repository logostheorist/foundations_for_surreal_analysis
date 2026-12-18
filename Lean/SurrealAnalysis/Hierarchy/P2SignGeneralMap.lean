import SurrealAnalysis.Hierarchy.P2SignGeneralCuts

/-! Canonical recursion and surjectivity at a positive level over an
arbitrary initial map satisfying the hypotheses. -/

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

def wf : WellFounded (fun x y : Surreal.{u} => length x < length y) :=
  InvImage.wf length wellFounded_lt

open scoped Classical in
def step (B : Sides.{u}) (G : I → Unary.{u}) (x : Surreal.{u})
    (prev : ∀ y, length y < length x → Surreal.{u}) :=
  Compounds.Syntax.read (cut G (fun y => if h : length y < length x then prev y h else 0)
    B (canonical x))

def next (B : Sides.{u}) (G : I → Unary.{u}) : Unary.{u} :=
  wf.fix (C := fun _ => Surreal.{u}) (step B G)

theorem local_cut (g : Unary.{u}) (h : ∀ y, Prior y x → g y = f y) :
    cut G g B (canonical x) = cut G f B (canonical x) := by
  have l : lefts g B (canonical x) = lefts f B (canonical x) := by
    unfold lefts
    rw [Set.image_congr (show Set.EqOn (fun t => 2*g t) (fun t => 2*f t) (canonical x).L from
      fun t p => congrArg _ (h t p.1))]
  have r : rights g B (canonical x) = rights f B (canonical x) := by
    unfold rights
    rw [Set.image_congr (show Set.EqOn (fun t => g t/2) (fun t => f t/2) (canonical x).R from
      fun t p => congrArg (· / 2) (h t p.1))]
  rw [cut,cut,l,r]

theorem next_eq (B : Sides.{u}) (G : I → Unary.{u}) (x : Surreal.{u}) :
    next B G x = Compounds.Syntax.read (cut G (next B G) B (canonical x)) := by
  conv => lhs; rw [next,WellFounded.fix_eq,step]
  apply congrArg Compounds.Syntax.read
  apply local_cut
  intro y h
  rw [dif_pos (prior_shorter h)]
  rfl

theorem can_small (x : Surreal.{u}) : SmallSides (canonical x) :=
  ⟨stage_small _ (length x) (fun _ h => prior_shorter h.1),
    stage_small _ (length x) (fun _ h => prior_shorter h.1)⟩

def Good (B : Sides.{u}) (G : I → Unary.{u}) (f : Unary.{u}) (x : Surreal.{u}) :=
  Presents (cut G f B (canonical x)) (f x) ∧ Common G (f x)

variable (s : System B G)
include s

theorem local_lt (h : x < y) (p : Prior x y ∨ Prior y x)
    (hx : Good B G f x) (hy : Good B G f y) : f x < f y := by
  rcases p with p|p
  · exact (double_lt (s.pow hx.2).pos).trans (hy.1.1.1 _
      ⟨[],_,.inr ⟨x,⟨p,h⟩,rfl⟩,rfl⟩)
  exact (hx.1.1.2 _ ⟨[],_,.inr ⟨y,⟨p,h⟩,rfl⟩,rfl⟩).trans (half_lt (s.pow hy.2).pos)

theorem compare_good (h : x < y) (hx : Good B G f x) (hy : Good B G f y)
    (prior : ∀ z, Prior z x → Good B G f z) : f x < f y := by
  by_cases p : Prior x y ∨ Prior y x
  · exact local_lt s h p hx hy
  obtain ⟨z,q,r,l|l⟩ := (lexicographic x y).mp
    ⟨h.ne,fun a => p (.inl a),fun a => p (.inr a)⟩
  · have hz := prior z q
    exact (local_lt s l.1 (.inr q) hx hz).trans (local_lt s l.2 (.inl r) hz hy)
  exact False.elim (h.asymm (l.1.trans l.2))

theorem next_good (x : Surreal.{u}) : Good B G (next B G) x := by
  induction x using wf.induction with
  | h x ih =>
    have prior : Earlier G (next B G) (canonical x) := by
      refine ⟨fun _ h => (ih _ (prior_shorter h.1)).2,fun _ h => (ih _ (prior_shorter h.1)).2,?_⟩
      intro y l z r
      exact compare_good s (l.2.trans r.2) (ih y (prior_shorter l.1)) (ih z (prior_shorter r.1))
        (fun t h => ih t ((prior_shorter h).trans (prior_shorter l.1)))
    have t := cut_small G (next B G) s.small (can_small x)
    letI := t.1
    letI := t.2
    obtain ⟨y,p,_⟩ := small_value (cut_separated s prior)
    have z := (next_eq B G x).trans (Compounds.Syntax.read_eq p)
    unfold Good
    rw [z]
    exact ⟨p,common_of_presented s prior (can_small x) p⟩

theorem next_strict : StrictMono (next B G) :=
  fun x y h => compare_good s h (next_good s x) (next_good s y) (fun z _ => next_good s z)

theorem fixed_between (h : Common G x)
    (t : Between ⟨next B G '' A.L,next B G '' A.R⟩ x) :
    Between (cut G (next B G) B A) x := by
  constructor
  · rintro _ ⟨w,z,l,rfl⟩
    apply lt_of_lt_of_eq _ (word_fixed h w)
    apply word_strict s.mono
    rcases l with l|⟨v,l,rfl⟩
    · exact (s.bounds h).1 _ l
    exact (s.pow (next_good s v).2).twice (s.pow h) (t.1 _ ⟨v,l,rfl⟩)
  rintro _ ⟨w,z,r,rfl⟩
  apply lt_of_eq_of_lt (word_fixed h w).symm
  apply word_strict s.mono
  rcases r with r|⟨v,r,rfl⟩
  · exact (s.bounds h).2 _ r
  exact (s.pow h).half (s.pow (next_good s v).2) (t.2 _ ⟨v,r,rfl⟩)

theorem ordinary_between (p : Between A x) : Between (cut G (next B G) B A) (next B G x) := by
  apply fixed_between s (next_good s x).2
  constructor
  · rintro _ ⟨t,q,rfl⟩
    exact next_strict s (p.1 _ q)
  rintro _ ⟨t,q,rfl⟩
  exact next_strict s (p.2 _ q)

theorem next_uniform (p : Presents A x) : Presents (cut G (next B G) B A) (next B G x) := by
  refine cofinal_value (next_good s x).1 ?_ (ordinary_between s p.1)
  have d := inverse_domination p
  constructor
  · rintro _ ⟨w,z,h,rfl⟩
    rcases h with q|⟨t,q,rfl⟩
    · exact ⟨_,⟨w,z,.inl q,rfl⟩,le_rfl⟩
    obtain ⟨v,hv,k⟩ := d.1 t q
    exact ⟨_,⟨w,_,.inr ⟨v,hv,rfl⟩,rfl⟩,(word_strict s.mono w).monotone
      (mul_le_mul_of_nonneg_left ((next_strict s).monotone k) (by norm_num))⟩
  rintro _ ⟨w,z,h,rfl⟩
  rcases h with q|⟨t,q,rfl⟩
  · exact ⟨_,⟨w,z,.inl q,rfl⟩,le_rfl⟩
  obtain ⟨v,hv,k⟩ := d.2 t q
  exact ⟨_,⟨w,_,.inr ⟨v,hv,rfl⟩,rfl⟩,(word_strict s.mono w).monotone
    (div_le_div_of_nonneg_right ((next_strict s).monotone k) (by norm_num))⟩

theorem next_prefix (p : Extends x y) : Extends (next B G x) (next B G y) :=
  (ehrlich.mp (next_good s x).1).2 _ (ordinary_between s (canonical_interval.mpr p))

theorem next_lower (x : Surreal.{u}) : length x ≤ length (next B G x) := by
  induction x using wf.induction with
  | h x ih =>
    by_contra! l
    let y := restrict x (length (next B G x)) l.le
    have p : Prior y x := prior_iff_restrict.mpr ⟨_,l,rfl⟩
    have q : Prior (next B G y) (next B G x) := ⟨next_prefix s p.1,(next_strict s).injective.ne p.2⟩
    exact (prior_shorter q).not_le ((length_restrict _ _).ge.trans (ih y (prior_shorter p)))

theorem next_onto (h : Common G x) : ∃ y, next B G y = x := by
  let T : Sides.{u} :=
    ⟨{v | length v ≤ length x ∧ next B G v < x},{v | length v ≤ length x ∧ x < next B G v}⟩
  have sep : Separated T :=
    fun _ p _ q => (next_strict s).lt_iff_lt.mp (p.2.trans q.2)
  letI : Small.{u} T.L := stage_small _ (succ (length x)) (fun _ p => lt_succ_iff.mpr p.1)
  letI : Small.{u} T.R := stage_small _ (succ (length x)) (fun _ p => lt_succ_iff.mpr p.1)
  obtain ⟨y,p,_⟩ := small_value sep
  have m : Between (cut G (next B G) B T) x := by
    apply fixed_between s h
    constructor
    · rintro _ ⟨t,q,rfl⟩
      exact q.2
    rintro _ ⟨t,q,rfl⟩
    exact q.2
  have low := (next_lower s y).trans ((next_uniform s p).2 _ m)
  refine ⟨y,le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun g => lt_irrefl _ (p.1.2 y ⟨low,g⟩)
  exact le_of_not_gt fun g => lt_irrefl _ (p.1.1 y ⟨low,g⟩)

end Dissertation.Phase2.Signs.General
