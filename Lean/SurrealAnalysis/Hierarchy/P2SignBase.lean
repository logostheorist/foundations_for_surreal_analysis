import SurrealAnalysis.Hierarchy.P2SignSurjective

/-! The arbitrary-base case of the general fixed-point theorem in
chapter 5. Seed sets and the input representations tested in the
open-endpoint hypothesis are small in the ordinal universe. -/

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


def SmallSides (A : Sides.{u}) := Small.{u} A.L ∧ Small.{u} A.R

def act (B : Sides.{u}) (f : Unary.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨B.L ∪ f '' A.L, B.R ∪ f '' A.R⟩

def Regular (f : Unary.{u}) (B : Sides.{u}) :=
  ∀ ⦃A x⦄, SmallSides A → Presents A x → OpenEnds A → Presents (act B f A) (f x)

structure Base (f : Unary.{u}) (B : Sides.{u}) : Prop where
  small : SmallSides B
  power : ∀ x, Power (f x)
  strict : StrictMono f
  regular : Regular f B

theorem open_presentation (x : Surreal.{u}) :
    ∃ A, SmallSides A ∧ Presents A x ∧ OpenEnds A := by
  let t := eps (succ (length x))
  let A : Sides.{u} := ⟨{z | length z < t ∧ z < x},{z | length z < t ∧ x < z}⟩
  have u : length x < t := (lt_succ _).trans_le (phi_normal 1).le_apply
  have ht : omega0 ^ t = t := eps_omega_fixed _
  refine ⟨A,⟨stage_small _ t (fun _ h => h.1),stage_small _ t (fun _ h => h.1)⟩,
    cofinal_value (canonical_presents x) ?_ ⟨fun _ h => h.2,fun _ h => h.2⟩,?_⟩
  · exact ⟨fun z h => ⟨z,⟨(prior_shorter h.1).trans u,h.2⟩,le_rfl⟩,
      fun z h => ⟨z,⟨(prior_shorter h.1).trans u,h.2⟩,le_rfl⟩⟩
  exact ⟨fun z h => ⟨(z+x)/2,⟨(scaled_closed ht (Ranks.sum_closed ht h.1 u)).2,
    add_div_two_lt_right.mpr h.2⟩,left_lt_add_div_two.mpr h.2⟩,
    fun z h => ⟨(x+z)/2,⟨(scaled_closed ht (Ranks.sum_closed ht u h.1)).2,
    left_lt_add_div_two.mpr h.2⟩,add_div_two_lt_right.mpr h.2⟩⟩

theorem Base.between (p : Base f B) (x : Surreal.{u}) : Between B (f x) := by
  obtain ⟨A,s,g,u⟩ := open_presentation x
  have r := (p.regular s g u).1
  exact ⟨fun _ h => r.1 _ (.inl h),fun _ h => r.2 _ (.inl h)⟩

def seed (G : I → Unary.{u}) (B : Sides.{u}) : Sides.{u} :=
  ⟨spread G B.L,spread G B.R⟩

def lefts (f : Unary.{u}) (B A : Sides.{u}) := B.L ∪ (fun x => 2 * f x) '' A.L
def rights (f : Unary.{u}) (B A : Sides.{u}) := B.R ∪ (fun x => f x / 2) '' A.R

def cut (G : I → Unary.{u}) (f : Unary.{u}) (B A : Sides.{u}) : Sides.{u} :=
  ⟨spread G (lefts f B A),spread G (rights f B A)⟩

theorem spread_small {S : Set Surreal.{u}} (G : I → Unary.{u}) (s : Small.{u} S) :
    Small.{u} (spread G S) := by
  have e : spread G S = Set.range (fun z : List I × S => word G z.1 z.2.val) := by
    ext z
    exact ⟨fun ⟨w,t,h,u⟩ => ⟨⟨w,⟨t,h⟩⟩,u⟩,fun ⟨v,e⟩ => ⟨_,_,v.2.property,e⟩⟩
  rw [e]
  exact small_range _

theorem seed_small (G : I → Unary.{u}) (s : SmallSides B) : SmallSides (seed G B) :=
  ⟨spread_small G s.1,spread_small G s.2⟩

theorem cut_small (G : I → Unary.{u}) (f : Unary.{u}) (s : SmallSides B) (t : SmallSides A) :
    SmallSides (cut G f B A) := by
  letI := t.1
  letI := t.2
  letI := s.1
  letI := s.2
  letI := small_image.{u} (fun x => 2*f x) A.L
  letI := small_image.{u} (fun x => f x/2) A.R
  exact ⟨spread_small G (small_union _ _),spread_small G (small_union _ _)⟩

def Sub (A B : Sides.{u}) := A.L ⊆ B.L ∧ A.R ⊆ B.R

structure System (B : Sides.{u}) (G : I → Unary.{u}) : Prop where
  small : SmallSides B
  inhabited : Nonempty I
  bounded : ∀ i x, Between B (G i x)
  mono : ∀ i, StrictMono (G i)
  power : ∀ i t, Power (G i t)
  pair : ∀ i j, i = j ∨ (∀ x, G i (G j x) = G j x) ∨ (∀ x, G j (G i x) = G i x)
  regular : ∀ i, ∃ C, Sub C (seed G B) ∧ Regular (G i) C

theorem System.pow (s : System B G) (h : Common G x) : Power x := by
  obtain ⟨i⟩ := s.inhabited
  exact (h i) ▸ s.power i x

theorem System.bounds (s : System B G) (h : Common G x) : Between B x := by
  obtain ⟨i⟩ := s.inhabited
  exact (h i) ▸ s.bounded i x

theorem System.double (s : System B G) (h : Common G x) (i : I) :
    2*x < G i (2*x) :=
  (s.pow h).twice (s.power _ _) ((h i).symm.trans_lt (s.mono i (double_lt (s.pow h).pos)))

theorem System.half (s : System B G) (h : Common G x) (i : I) :
    G i (x/2) < x/2 :=
  (s.power _ _).half (s.pow h) ((s.mono i (half_lt (s.pow h).pos)).trans_eq (h i))

end Dissertation.Phase2.Signs.General
