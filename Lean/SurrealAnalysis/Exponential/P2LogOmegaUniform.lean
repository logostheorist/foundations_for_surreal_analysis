import SurrealAnalysis.Exponential.P2LogOmegaBounds

/-! The four separation checks, the canonical construction and the
inverse cofinality argument. No logarithm or exponential laws assumed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.LogOmega
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 (length)
open Cuesta (omega_multiple_lt omega_pos)
open Dissertation.CutReview (om_strict)
open scoped Dissertation.Phase2.Cuesta
open Syntax

variable {a b c x : Surreal.{u}} {f : Map.{u}}

/-- The quotient at the sum of two divisors is a weighted mean. -/
theorem split_gap (a b : Surreal.{u}) (n m : ℕ) :
    gap (a+b) (n+m+1) < gap a n + gap b m := by
  let w := max (a / (n+1 : Surreal)) (b / (m+1 : Surreal))
  have e : a ≤ w * (n+1 : Surreal) := (div_le_iff₀ (divisor n)).mp (le_max_left _ _)
  have d : b ≤ w * (m+1 : Surreal) := (div_le_iff₀ (divisor m)).mp (le_max_right _ _)
  have r : (a+b) / (↑(n+m+1 : ℕ)+1 : Surreal) ≤ w := by
    rw [div_le_iff₀ (divisor _),Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [e,d]
  apply lt_of_le_of_lt (om_strict.monotone r)
  unfold w gap
  rcases le_total (a / (n+1 : Surreal)) (b / (m+1 : Surreal)) with h|h
  · rw [max_eq_right h]
    exact lt_add_of_pos_left _ (omega_pos _)
  rw [max_eq_left h]
  exact lt_add_of_pos_right _ (omega_pos _)

private theorem shift (p : a < x) (q : b < x) (ha : Good f a) (hb : Good f b)
    (n m : ℕ) : f a + (n+1 : Surreal) < f b + gap (x-b) m := by
  have s := large (sub_pos.mpr q) (n+1) m
  rw [Nat.cast_add,Nat.cast_one] at s
  rcases lt_trichotomy a b with l|rfl|l
  · exact add_lt_add (strict l ha hb) s
  · exact add_lt_add_left s _
  have t := (bounds l hb ha m).2
  have d := double_gap (sub_lt_sub_right p b) m
  have z := large (sub_pos.mpr l) (n+1) m
  rw [Nat.cast_add,Nat.cast_one] at z
  linarith only [t,d,z]

private theorem reflect (p : x < a) (q : x < b) (ha : Good f a) (hb : Good f b)
    (n m : ℕ) : f a - gap (a-x) n < f b - (m+1 : Surreal) := by
  have s := large (sub_pos.mpr p) (m+1) n
  rw [Nat.cast_add,Nat.cast_one] at s
  rcases lt_trichotomy a b with l|rfl|l
  · exact sub_lt_sub (strict l ha hb) s
  · exact sub_lt_sub_left s _
  have t := (bounds l hb ha n).2
  have d := double_gap (sub_lt_sub_left q a) n
  have z := large (sub_pos.mpr l) (m+1) n
  rw [Nat.cast_add,Nat.cast_one] at z
  linarith only [t,d,z]

theorem separation (ih : ∀ a, Prior a x → Good f a) :
    Dissertation.B025.Separated (cut f x (canonical x)) := by
  rintro _ (⟨a,p,n,rfl⟩|⟨a,p,n,rfl⟩) _ (⟨b,q,m,rfl⟩|⟨b,q,m,rfl⟩)
  · have t := (bounds (p.2.trans q.2) (ih a p.1) (ih b q.1) (n+m+1)).1
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at t
    linarith only [t]
  · exact shift p.2 q.2 (ih a p.1) (ih b q.1) n m
  · exact reflect p.2 q.2 (ih a p.1) (ih b q.1) n m
  have t := (bounds (q.2.trans p.2) (ih b q.1) (ih a p.1) (n+m+1)).2
  have s := split_gap (a-x) (x-b) n m
  rw [sub_add_sub_cancel] at s
  linarith only [t,s]

open Ordinal _root_.Order in
theorem canonical_value (x : Surreal.{u}) : Good L x := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih => exact good_of_separated (separation fun _ p => ih _ (prior_shorter p))

theorem uniform {A : Sides.{u}} (p : Presents A x) : Presents (cut L x A) (L x) := by
  have d := inverse_domination p
  have g := canonical_value.{u}
  apply cofinal_value (g x)
  · constructor
    · rintro _ (⟨a,h,n,rfl⟩|⟨a,h,n,rfl⟩)
      · obtain ⟨b,m,l⟩ := d.1 a h
        exact ⟨_,.inl ⟨b,m,n,rfl⟩,(lower_comparison l (p.1.1 _ m) (g _) (g _) n).1⟩
      obtain ⟨b,m,l⟩ := d.2 a h
      exact ⟨_,.inr ⟨b,m,n,rfl⟩,(upper_comparison (p.1.2 _ m) l (g _) (g _) n).2.2⟩
    rintro _ (⟨a,h,n,rfl⟩|⟨a,h,n,rfl⟩)
    · obtain ⟨b,m,l⟩ := d.2 a h
      exact ⟨_,.inl ⟨b,m,n,rfl⟩,(upper_comparison (p.1.2 _ m) l (g _) (g _) n).2.1⟩
    obtain ⟨b,m,l⟩ := d.1 a h
    exact ⟨_,.inr ⟨b,m,n,rfl⟩,(lower_comparison l (p.1.1 _ m) (g _) (g _) n).2⟩
  constructor
  · rintro _ (⟨a,h,n,rfl⟩|⟨a,h,n,rfl⟩)
    · linarith only [(bounds (p.1.1 _ h) (g _) (g _) n).1]
    linarith only [(bounds (p.1.2 _ h) (g _) (g _) n).2]
  rintro _ (⟨a,h,n,rfl⟩|⟨a,h,n,rfl⟩)
  · linarith only [(bounds (p.1.2 _ h) (g _) (g _) n).1]
  linarith only [(bounds (p.1.1 _ h) (g _) (g _) n).2]

theorem generated : Generated (liftOne L.{u}) := by
  apply Generated.adj (ar := ar) (G := stock) rule
  · rintro ⟨_|_⟩
    · exact .coord 0
    exact generated_omega
  refine ⟨by decide,⟨fun _ _ _ _ _ => zero_lt_one,fun _ _ _ _ _ => zero_lt_one⟩,
    Eval.equiv_uniformity.mp ?_⟩
  intro x C p
  rw [output]
  exact uniform (p.1 0)

theorem identification (h : ∀ x, Good f x) : f = L := by
  have e := uniqueness stock rule (f := liftOne f) (by
    intro x
    rw [Syntax.Rule.cut,output]
    exact h _)
  exact funext fun a => congrFun e (fun _ => a)

end Dissertation.Phase2.Compounds.LogOmega
