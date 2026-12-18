import SurrealAnalysis.Exponential.P2SignG

/-! Uniform positive recursion on arbitrary presentations and the actual
epsilon-height rank, image and witness assertions. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Growth
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.Inverse Dissertation.LeaderGraph
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Dissertation.GroundDiagram (PositiveCuts leader_unique)
open Dissertation.GuardComparison (OrdinalCuts)
variable {x y c : Surreal.{u}}
local notation "ι" => Ordinal.toSurreal

theorem g_strict (p : 0 < x) (l : x < y) : g x < g y :=
  h_strict.lt_iff_lt.mp (by rw [right_inv x p,right_inv y (p.trans l)]; exact l)

theorem g_mono (p : 0 < x) (l : x ≤ y) : g x ≤ g y := by
  rcases l.eq_or_lt with rfl|q
  · exact le_rfl
  exact (g_strict p q).le

def gOptions (A : Sides.{u}) (c : Surreal.{u}) : Sides.{u} :=
  ⟨{c} ∪ {z | ∃ l ∈ A.L, 0 < l ∧ z = g l}, {z | ∃ r ∈ A.R, z = g r}⟩

theorem g_uniform {A : Sides.{u}} (p : 0 < x) (l : Leader x c) (w : Presents A x) :
    Presents (gOptions A c) (g x) := by
  obtain ⟨d,k,t⟩ := g_canonical x p
  rw [leader_unique k l] at t
  apply cofinal_value t
  · have dom := inverse_domination w
    constructor
    · rintro z (r|⟨a,r,q,rfl⟩)
      · exact ⟨z,.inl r,le_rfl⟩
      obtain ⟨v,m,n⟩ := dom.1 _ r
      exact ⟨_,.inr ⟨v,m,q.trans_le n,rfl⟩,g_mono q n⟩
    · rintro _ ⟨a,r,rfl⟩
      obtain ⟨v,m,n⟩ := dom.2 _ r
      exact ⟨_,⟨v,m,rfl⟩,g_mono (p.trans (w.1.2 _ m)) n⟩
  constructor
  · rintro z (r|⟨a,r,q,rfl⟩)
    · exact t.1.1 _ (.inl r)
    exact g_strict q (w.1.1 _ r)
  rintro _ ⟨a,r,rfl⟩
  exact g_strict p (w.1.2 _ r)

theorem g_ordinal : OrdinalCuts g.{u} := by
  intro a p
  let A : Sides.{u} := ⟨{x | ∃ b < a, x = ι b},∅⟩
  have w : Presents A (ι a) := by
    refine ⟨⟨?_,fun _ q => False.elim q⟩,?_⟩
    · rintro _ ⟨b,l,rfl⟩
      exact toSurreal.strictMono l
    intro z t
    rw [length_ordinal]
    exact le_of_not_gt fun bad => (t.1 _ ⟨length z,bad,rfl⟩).not_le (le_length z)
  obtain ⟨c,l⟩ := leader_exists p.ne'
  refine ⟨c,l,?_⟩
  have t := g_uniform p l w
  convert t using 2
  all_goals
    ext v
    simp [A,gOptions]
    <;> aesop

theorem length_bounds (x y : Surreal.{u}) (p : 0 < y) :
    length (h x) ≤ omega0 ^ (length x + 1) ∧ length (g y) ≤ length y + 1 :=
  ⟨h_length h_canonical _,g_length g_canonical _ p⟩

theorem ranks : VR h.{u} = 0 ∧ BVR h = 0 ∧
    VR (restrictZero positives g.{u}) = 0 ∧ BVR (restrictZero positives g.{u}) = 0 :=
  ⟨(h_ranks h_canonical).1,(h_ranks h_canonical).2,g_ranks g_canonical⟩

theorem bijection (γ : Ordinal.{u}) :
    Set.BijOn h (tree (eps γ)) (positives ∩ tree (eps γ)) ∧
    Set.InvOn g h (tree (eps γ)) (positives ∩ tree (eps γ)) := by
  have q := positive_image h_canonical g_canonical inverse γ
  refine ⟨⟨?_,h_strict.injective.injOn,fun _ a => q.symm ▸ a⟩,?_,?_⟩
  · intro x a
    rw [← q]
    exact ⟨x,a,rfl⟩
  · exact fun x _ => left_inv x
  exact fun y b => right_inv y b.1

end Dissertation.Phase2.Signs.Growth
