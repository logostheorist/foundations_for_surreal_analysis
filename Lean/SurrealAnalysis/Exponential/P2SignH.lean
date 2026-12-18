import SurrealAnalysis.Exponential.P2SignHSyntax

/-! Construction of the positive map h from the individual rule. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Growth
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.Inverse Dissertation.LeaderGraph
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Dissertation.B045 Dissertation.B047
open Compounds Compounds.Syntax
variable {x y : Surreal.{u}}

def Good (x : Surreal.{u}) := Presents (cut h x (canonical x)) (h x)

theorem Good.compare (l : x < y) (p : Prior x y ∨ Prior y x)
    (a : Good x) (b : Good y) : h x < h y := by
  rcases p with p|p
  · exact b.1.1 _ (.inr ⟨_,⟨p,l⟩,rfl⟩)
  exact a.1.2 _ (.inl ⟨_,⟨p,l⟩,rfl⟩)

theorem local_order (l : x < y) (a : Good x) (b : Good y)
    (prior : ∀ z, Prior z x → Good z) : h x < h y := by
  by_cases p : Prior x y ∨ Prior y x
  · exact Good.compare l p a b
  obtain ⟨z,p,q,d|d⟩ := (lexicographic x y).mp
    ⟨l.ne,fun r => p (.inl r),fun r => p (.inr r)⟩
  · exact (Good.compare d.1 (.inr p) a (prior _ p)).trans (Good.compare d.2 (.inl q) (prior _ p) b)
  exact False.elim (l.asymm (d.1.trans d.2))

theorem part_positive (x : Surreal.{u}) (n : ℕ) :
    0 < Surreal.powHalf n * omegaMap x := (onto x).choose.part_pos n

theorem h_canonical : HCut h.{u} := by
  change ∀ x : Surreal.{u}, Good x
  intro x
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    apply h_presents
    rintro _ (rfl|⟨a,q,rfl⟩) _ (⟨b,r,rfl⟩|⟨n,rfl⟩)
    · exact (ih b (prior_shorter r.1)).1.1 _ (.inl rfl)
    · exact part_positive x n
    · exact local_order (q.2.trans r.2) (ih a (prior_shorter q.1)) (ih b (prior_shorter r.1))
        (fun z p => ih z ((prior_shorter p).trans (prior_shorter q.1)))
    · have t := (ih a (prior_shorter q.1)).1.2 _ (.inr ⟨n,rfl⟩)
      exact t.trans (mul_lt_mul_of_pos_left (Dissertation.CutReview.om_strict q.2)
        (pos_of_mul_pos_left (part_positive a n) (Cuesta.omega_pos a).le))

theorem h_strict : StrictMono h.{u} := fun x y l =>
  local_order l (h_canonical x) (h_canonical y) (fun z _ => h_canonical z)

theorem h_uniform {A : Sides.{u}} (p : Presents A x) : Presents (cut h x A) (h x) := by
  refine cofinal_value (h_canonical x) ?_ ?_
  · have d := inverse_domination p
    constructor
    · rintro _ (rfl|⟨a,q,rfl⟩)
      · exact ⟨_,.inl rfl,le_rfl⟩
      obtain ⟨b,r,k⟩ := d.1 a q
      exact ⟨_,.inr ⟨b,r,rfl⟩,h_strict.monotone k⟩
    · rintro _ (⟨a,q,rfl⟩|⟨n,rfl⟩)
      · obtain ⟨b,r,k⟩ := d.2 a q
        exact ⟨_,.inl ⟨b,r,rfl⟩,h_strict.monotone k⟩
      exact ⟨_,.inr ⟨n,rfl⟩,le_rfl⟩
  constructor
  · rintro _ (rfl|⟨a,q,rfl⟩)
    · exact h_positive h_canonical x
    exact h_strict (p.1.1 _ q)
  · rintro _ (⟨a,q,rfl⟩|⟨n,rfl⟩)
    · exact h_strict (p.1.2 _ q)
    exact (h_canonical x).1.2 _ (.inr ⟨n,rfl⟩)

theorem h_generated : Generated (liftOne h.{u}) := by
  apply Generated.adj (G := stock) rule (fun _ => generated_omega)
  refine ⟨by decide,⟨?_,?_⟩,Eval.equiv_uniformity.mp ?_⟩
  · rintro ⟨_|_⟩ _ _ _ _ <;> exact zero_lt_one
  · rintro (_|_) _ _ _ _ <;> exact zero_lt_one
  intro x C p
  rw [rule_output]
  exact h_uniform (p.1 0)

theorem index_lt_iff {c : Surreal.{u}} (p : 0 < y) (l : Leader y c) :
    c < x ↔ ∀ n : ℕ, y < Surreal.powHalf n * omegaMap x := by
  have s : c < x ↔ ¬ Dom (omegaMap x) y := by
    constructor
    · exact fun r t => scale_order r (t.trans l.1)
    intro t
    by_contra! k
    have a : |omegaMap x| ≤ |omegaMap c| := by
      rw [abs_of_pos (Cuesta.omega_pos x),abs_of_pos (Cuesta.omega_pos c)]
      exact Dissertation.CutReview.om_strict.monotone k
    exact t ((Dom.of_le a).trans l.2)
  rw [s]
  constructor
  · intro r n
    rw [← abs_of_pos p]
    exact Scale.tiny_part (d := (onto x).choose) r n
  intro r
  exact Scale.confined (d := (onto x).choose) (z := y) (by
    intro n
    rw [abs_of_pos p]
    exact r n)

theorem h_index {c : Surreal.{u}} (l : Leader (h x) c) : c < x :=
  (index_lt_iff (h_positive h_canonical x) l).mpr fun n =>
    (h_canonical x).1.2 _ (.inr ⟨n,rfl⟩)

end Dissertation.Phase2.Signs.Growth
