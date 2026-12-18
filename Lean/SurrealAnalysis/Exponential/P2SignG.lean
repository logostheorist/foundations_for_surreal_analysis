import SurrealAnalysis.Exponential.P2SignH

/-! The inverse g exists by a second birthday induction. The leading
exponent in the left option imposes exactly the extra right constraints
of h. No exponential or logarithm identity is assumed. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Growth
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.Inverse Dissertation.LeaderGraph
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Dissertation.B025 (Separated small_value stage_small)
open Dissertation.GroundDiagram (PositiveCuts)
open scoped Classical

def g (y : Surreal.{u}) : Surreal.{u} :=
  if q : ∃ x, h x = y then q.choose else 0

theorem left_inv (x : Surreal.{u}) : g (h x) = x := by
  have q : ∃ z, h z = h x := ⟨x,rfl⟩
  rw [g,dif_pos q]
  exact h_strict.injective q.choose_spec

def inputs (y : Surreal.{u}) := {z | z ∈ (canonical y).L ∧ 0 < z}

def options (y c : Surreal.{u}) : Sides.{u} :=
  ⟨insert c (g '' inputs y),g '' (canonical y).R⟩

variable {x y c : Surreal.{u}}

def Known (y : Surreal.{u}) := ∀ z, Prior z y → 0 < z → h (g z) = z

theorem index_of_le (p : 0 < y) (l : Leader y c) (k : y ≤ h x) : c < x :=
  (index_lt_iff p l).mpr fun n => k.trans_lt ((h_canonical x).1.2 _ (.inr ⟨n,rfl⟩))

theorem separated (p : 0 < y) (l : Leader y c) (ih : Known y) : Separated (options y c) := by
  rintro _ (rfl|⟨z,⟨s,pz⟩,rfl⟩) _ ⟨r,t,rfl⟩
  · exact index_of_le p l (t.2.le.trans_eq (ih r t.1 (p.trans t.2)).symm)
  exact h_strict.lt_iff_lt.mp (by
    rw [ih z s.1 pz,ih r t.1 (p.trans t.2)]
    exact s.2.trans t.2)

theorem exact_value (p : 0 < y) (l : Leader y c) (ih : Known y)
    (showing : Presents (options y c) x) : h x = y := by
  have between : Between (cut h x (canonical x)) y := by
    constructor
    · rintro _ (rfl|⟨a,⟨s,t⟩,rfl⟩)
      · exact p
      by_contra! high
      apply (prior_shorter s).not_le (showing.2 a ?_)
      constructor
      · rintro _ (rfl|⟨z,⟨q,pz⟩,rfl⟩)
        · exact index_of_le p l high
        exact h_strict.lt_iff_lt.mp ((ih z q.1 pz).trans_lt (q.2.trans_le high))
      exact fun _ r => t.trans (showing.1.2 _ r)
    rintro _ (⟨a,⟨s,t⟩,rfl⟩|⟨n,rfl⟩)
    · by_contra! low
      apply (prior_shorter s).not_le (showing.2 a ?_)
      refine ⟨fun _ q => (showing.1.1 _ q).trans t,?_⟩
      rintro _ ⟨z,q,rfl⟩
      exact h_strict.lt_iff_lt.mp ((low.trans_lt q.2).trans_eq (ih z q.1 (p.trans q.2)).symm)
    exact (index_lt_iff p l).mp (showing.1.1 c (.inl rfl)) n
  by_contra ne
  have s : Prior (h x) y := ⟨Dissertation.B025.simplest (h_canonical x) between,ne⟩
  rcases lt_or_gt_of_ne ne with r|r
  · exact (showing.1.1 _ (.inr ⟨h x,⟨⟨s,r⟩,h_positive h_canonical x⟩,left_inv x⟩)).false
  exact (showing.1.2 _ ⟨h x,⟨s,r⟩,left_inv x⟩).false

theorem inverse_step (p : 0 < y) (l : Leader y c) (ih : Known y) :
    h (g y) = y ∧ Presents (options y c) (g y) := by
  letI : Small.{u} (inputs y) := stage_small _ (length y) (fun _ t => prior_shorter t.1.1)
  letI : Small.{u} (canonical y).R := stage_small _ (length y) (fun _ t => prior_shorter t.1)
  letI : Small.{u} (options y c).L := by
    change Small.{u} (insert c (g '' inputs y) : Set Surreal.{u})
    infer_instance
  letI : Small.{u} (options y c).R := small_image _ (canonical y).R
  obtain ⟨x,t,_⟩ := small_value (separated p l ih)
  have e := exact_value p l ih t
  rw [show g y = x by rw [← e,left_inv]]
  exact ⟨e,t⟩

theorem right_inv (y : Surreal.{u}) (p : 0 < y) : h (g y) = y := by
  induction y using (InvImage.wf length wellFounded_lt).induction with
  | h y ih =>
    obtain ⟨c,l⟩ := leader_exists p.ne'
    exact (inverse_step p l (fun z t => ih z (prior_shorter t))).1

theorem inverse : InverseOn positives h.{u} g :=
  ⟨h_positive h_canonical,left_inv,fun y p => right_inv y p⟩

theorem g_canonical : PositiveCuts g.{u} := by
  intro y p
  obtain ⟨c,l⟩ := leader_exists p.ne'
  have w := (inverse_step p l (fun z _ => right_inv z)).2
  refine ⟨c,l,?_⟩
  convert w using 2
  all_goals
    ext v
    simp [options,inputs,eq_comm] <;> aesop

end Dissertation.Phase2.Signs.Growth
