import SurrealAnalysis.BirthdayFields.P2CuestaEnvelope

/-! Capture the normalized tail by induction on the decreasing support,
using successive Taylor evaluations strictly above each scale. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}

open Dissertation.B045 Dissertation.B047
open Dissertation.B045.Scale (coeff active)
open Ordinal _root_.Order
open scoped Classical NaturalOps
open Dissertation.Phase2.Summation
variable {D : Ordinal.{u}} {d e f : Scale.{u}}

open Polynomial
open Dissertation.Phase2.Witness.Hull (Over RootClosed all_coeff)
variable {p q : Polynomial Surreal.{u}} {i j : ℕ} {a b : Surreal.{u}}

variable {w : Surreal.{u}}

theorem before_difference (a : f ∈ active (d.weak.trunc x - e.weak.trunc x))
    (l : d.val ≤ e.val) : f ∈ active x ∧ d.val < f.val ∧ f.val ≤ e.val := by
  rw [← f.nonzero_iff,NormalForm.coeff_sub,Scale.weak_coeff,Scale.weak_coeff] at a
  by_cases u : e.val < f.val
  · rw [if_pos (l.trans_lt u),if_pos u,_root_.sub_self] at a
    exact (a rfl).elim
  rw [if_neg u,_root_.sub_zero] at a
  by_cases t : d.val < f.val
  · rw [if_pos t] at a
    exact ⟨f.nonzero_iff.1 a,t,le_of_not_gt u⟩
  rw [if_neg t] at a
  exact (a rfl).elim

theorem after_support (a : f ∈ active (x - e.weak.trunc x)) :
    f ∈ active x ∧ f.val ≤ e.val := by
  rw [← f.nonzero_iff,NormalForm.coeff_sub,Scale.weak_coeff] at a
  by_cases u : e.val < f.val
  · rw [if_pos u,_root_.sub_self] at a
    exact (a rfl).elim
  rw [if_neg u,_root_.sub_zero] at a
  exact ⟨f.nonzero_iff.1 a,le_of_not_gt u⟩

theorem SupportMonoid.tail (h : SupportMonoid w) (m : e ∈ active x)
    (top : ∀ d ∈ active x, d.val ≤ e.val → TopIndex (taylor x q) (power d) 1)
    (c : ∀ i ∈ (taylor (e.weak.trunc x) q).support, active (normCoeff q x e i) ⊆ active w) :
    active ((x-e.weak.trunc x)/e.val) ⊆ active w := by
  have key (d : active x) : d.val.val ≤ e.val → normalizedScale d.val e ∈ active w := by
    induction d using (earlier_wf x).induction with
    | h d ih =>
      intro l
      have b : active ((d.val.weak.trunc x-e.weak.trunc x)/e.val) ⊆ active w := by
        intro t k
        obtain ⟨f,u,rfl⟩ := normalized_active k
        obtain ⟨a,r,s⟩ := before_difference u l
        exact ih ⟨_,a⟩ r s
      exact h.normalized c b ((top e m le_rfl).normalized m (top _ d.property l) d.property)
  intro t k
  obtain ⟨d,u,rfl⟩ := normalized_active k
  obtain ⟨a,l⟩ := after_support u
  exact key ⟨_,a⟩ l

theorem tail_contained (h : omega0 ^ D = D) (m : e ∈ active x)
    (before : e.weak.trunc x ∈ Facts.epsilonField h) (scale : e.val ∈ Facts.epsilonField h)
    (o : Over (Facts.epsilonField h : Set Surreal) q)
    (top : ∀ d ∈ active x, d.val ≤ e.val → TopIndex (taylor x q) (power d) 1) :
    x ∈ Facts.epsilonField h := by
  let E := Facts.epsilonField h
  have cmem (i) (_ : i ∈ (taylor (e.weak.trunc x) q).support) : normCoeff q x e i ∈ E :=
    E.div_mem (E.mul_mem (all_coeff E (over_taylor o before) i) (E.pow_mem scale i))
      (eval_over o before)
  obtain ⟨w,k,r,c⟩ := monoid_support h cmem (fun _ a => (top _ m le_rfl).finite m a)
  have b := support_mem h k (r.tail m top c)
  have t := E.add_mem (E.mul_mem b scale) before
  rwa [div_mul_cancel₀ _ e.pos.ne',sub_add_cancel] at t

end Dissertation.Phase2.Cuesta.Ehrlich
