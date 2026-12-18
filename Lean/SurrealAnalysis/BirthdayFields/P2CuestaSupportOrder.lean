import SurrealAnalysis.BirthdayFields.P2CuestaCardinalFields
import SurrealAnalysis.NormalForms.P2Summable

/-! At an epsilon height, arbitrary real coefficients and deletions on a
fixed support stay inside the field. -/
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

theorem support_decreasing (x : Surreal.{u}) : (active x).WellFoundedOn earlier :=
  (InvImage.wf (fun z : active x => (supportScan x).before z.val) Ordinal.lt_wf).mono
    (fun a _ l => (supportScan x).step _ _ a.property l)

theorem support_subset (s : active x ⊆ active y) : nu x ≤ nu y := by
  have m : nu x ≤ nu y ♯ nu 0 :=
    (supportScan y).merge (supportScan (0 : Surreal.{u})) (supportScan x)
      (fun _ h => Or.inl (s h))
  rwa [(nu_zero_iff _).2 rfl,nadd_zero] at m

theorem support_mem (h : omega0 ^ D = D) (m : y ∈ Facts.epsilonField h)
    (s : active x ⊆ active y) : x ∈ Facts.epsilonField h := by
  have l := (Facts.mem_epsilonField h _).1 m
  let t := omega0 ^ succ (length y)
  have b : t < D := ((opow_lt_opow_iff_right one_lt_omega0).2
    ((Facts.epsilon_limit h).succ_lt l)).trans_eq h
  have c : nu x < D := ((support_subset s).trans (support_shorter y)).trans_lt l
  have bound (e) (a : e ∈ active x) : length (Scale.term x e) ≤ t := by
    rw [term_eq]
    apply Facts.real_multiple
    rw [← scale_value]
    exact (Facts.scale_shorter (s a)).trans_lt (Facts.strict_power _)
  apply (Facts.mem_epsilonField h _).2
  apply (Facts.support_bound x t bound).trans_lt
  exact (Facts.natural_principal D (b.trans_eq (Facts.epsilon_tower h).symm)
    (c.trans_eq (Facts.epsilon_tower h).symm)).trans_eq (Facts.epsilon_tower h)

theorem support_indicator (h : omega0 ^ D = D) (m : y ∈ Facts.epsilonField h)
    {s : Set Scale.{u}} (i : s ⊆ active y) :
    ∃ x ∈ Facts.epsilonField h, active x = s ∧ ∀ d, 0 ≤ coeff x d := by
  let c := fun d => if d ∈ s then (1 : ℝ) else 0
  have eq : Function.support c = s := by ext; simp [Function.mem_support,c]
  haveI : Small.{u} (Function.support c) := by
    rw [eq]
    haveI := Scale.small_support y
    exact small_of_injective (Set.inclusion_injective i)
  obtain ⟨x,a,_⟩ := Summation.realize c (by rw [eq]; exact (support_decreasing y).mono le_rfl i)
  have act : active x = s := by
    rw [← eq,← a]
    exact Set.ext (fun d => d.nonzero_iff.symm)
  exact ⟨x,support_mem h m (act.symm ▸ i),act,fun d => by rw [a]; unfold c; split <;> simp⟩

theorem positive_union (h : omega0 ^ D = D) {s t : Set Scale.{u}}
    (m : x ∈ Facts.epsilonField h) (n : y ∈ Facts.epsilonField h)
    (a : s ⊆ active x) (b : t ⊆ active y) :
    ∃ z ∈ Facts.epsilonField h, active z = s ∪ t := by
  obtain ⟨x,m,rfl,p⟩ := support_indicator h m a
  obtain ⟨y,n,rfl,q⟩ := support_indicator h n b
  refine ⟨x+y, (Facts.epsilonField h).add_mem m n,Set.Subset.antisymm (active_add x y) ?_⟩
  intro d c
  apply d.nonzero_iff.1
  rw [Scale.coeff_add,Pi.add_apply]
  rcases c with l|r
  · exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (p d) (d.nonzero_iff.2 l).symm) (q d)).ne'
  · exact (add_pos_of_nonneg_of_pos (p d) (lt_of_le_of_ne (q d) (d.nonzero_iff.2 r).symm)).ne'

end Dissertation.Phase2.Cuesta.Ehrlich
