import SurrealAnalysis.Exponential.P2PositiveLog
import SurrealAnalysis.NormalForms.P2CuestaNetSigns

/-! Surjectivity from the Taylor cut and agreement of polynomial signs
on both approaches to a missing cut of a small initial field. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B025 Dissertation.SurdReview Cuesta Cuesta.Ehrlich
open Dissertation.B060 (length)
open Polynomial Filter
open scoped Dissertation.Phase2.Cuesta

def exponentialOps : Witness.Hull.Operations.{u} :=
  ⟨PUnit,fun _ => 1,fun _ a => candidate (a 0)⟩

variable {F : Subfield Surreal.{u}} {x y z t : Surreal.{u}}

theorem field_for (S : Set Surreal.{u}) [Small.{u} S] :
    ∃ F : Subfield Surreal.{u}, Small.{u} F ∧ S ⊆ F ∧ Initial F ∧ Witness.Hull.RootClosed F ∧
      ∀ t ∈ F, candidate t ∈ F := by
  refine ⟨Witness.Hull.field exponentialOps S,field_small _ _,Witness.Hull.included _ _,?_,?_,?_⟩
  · exact (initial_iff _).2 ((Signs.Tree.initial_iff _ _).2
      (fun _ h _ p => Witness.Hull.initial _ _ p h))
  · exact fun _ n c _ e => Witness.Hull.roots n c e
  · exact fun t h => Witness.Hull.preserved exponentialOps S PUnit.unit (fun _ => t) (fun _ => h)

def series (p : F[X]) (n : ℕ) : F[X] :=
  ∑ i ∈ Finset.range (n+1), p^i * C ((i.factorial : F)⁻¹)

theorem series_eval (p : F[X]) (n : ℕ) (z : Surreal) :
    (series p n).eval₂ F.subtype z = T (p.eval₂ F.subtype z) n := by
  simp [series,T,eval₂_finset_sum,eval₂_mul,eval₂_pow,eval₂_C,div_eq_mul_inv]

private theorem polynomial_test {ι : Type v} {l : Filter ι} [NeBot l] {a : ι → Surreal.{u}}
    (i : Initial F) (r : Witness.Hull.RootClosed F) (s : First F z) (nz : z ∉ F)
    (m : Approaches F z l a) (p q : F[X])
    (h : ∀ᶠ j in l, p.eval₂ F.subtype (a j) < q.eval₂ F.subtype (a j)) :
    p.eval₂ F.subtype z < q.eval₂ F.subtype z := by
  obtain ⟨j,e,k⟩ := (((net_agree i s m r nz (max p.natDegree q.natDegree)).lt
    (le_max_left _ _) (le_max_right _ _)).and h).exists
  exact e.mpr k

theorem all_taylor (ne : y ≠ z) (n : ℕ) (m : 0 < T (z-y) n)
    (k : 0 ≤ z-y ∨ ∃ j, n = 2*j+1) : candidate y * T (z-y) n < candidate z := by
  apply bounds taylor_bounds ne (canonical_good taylor_bounds _) (canonical_good taylor_bounds _)
  refine ⟨m,?_⟩
  by_cases u : 0 ≤ z-y
  · exact ⟨n,by rw [weight,if_pos u]⟩
  obtain ⟨j,rfl⟩ := k.resolve_left u
  exact ⟨j,by rw [weight,if_neg u]⟩

private theorem moved {ι : Type v} {l : Filter ι} {a : ι → Surreal.{u}}
    (m : Approaches F z l a) (ht : t ∈ F) (ne : t ≠ z) {w : Surreal.{u}}
    (hw : w ∈ factors (z-t)) :
    ∃ n, w = T (z-t) n ∧ ∀ᶠ j in l,
      t ≠ a j ∧ (0 ≤ a j-t ∨ ∃ k, n = 2*k+1) := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨n,e⟩ := pos_factor (sub_pos.mpr h) hw
    exact ⟨n,e,(m.left ⟨t,ht⟩ h).mono fun _ v => ⟨v.ne,.inl (sub_nonneg.mpr v.le)⟩⟩
  obtain ⟨_,n,rfl⟩ := hw
  rw [weight,if_neg (sub_neg.mpr h).not_le]
  exact ⟨_,rfl,(m.right ⟨t,ht⟩ h).mono fun _ v => ⟨v.ne',.inr ⟨n,rfl⟩⟩⟩

private theorem reverse_moved {ι : Type v} {l : Filter ι} {a : ι → Surreal.{u}}
    (m : Approaches F z l a) (ht : t ∈ F) (ne : t ≠ z) {w : Surreal.{u}}
    (hw : w ∈ factors (t-z)) :
    ∃ n, w = T (t-z) n ∧ ∀ᶠ j in l,
      a j ≠ t ∧ (0 ≤ t-a j ∨ ∃ k, n = 2*k+1) := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨_,n,rfl⟩ := hw
    rw [weight,if_neg (sub_neg.mpr h).not_le]
    exact ⟨_,rfl,(m.left ⟨t,ht⟩ h).mono fun _ v => ⟨v.ne',.inr ⟨n,rfl⟩⟩⟩
  obtain ⟨n,e⟩ := pos_factor (sub_pos.mpr h) hw
  exact ⟨n,e,(m.right ⟨t,ht⟩ h).mono fun _ v => ⟨v.ne,.inl (sub_nonneg.mpr v.le)⟩⟩

theorem image_prefix {ι κ : Type v} {l : Filter ι} {u' : Filter κ} [NeBot l] [NeBot u']
    {a : ι → Surreal.{u}} {b : κ → Surreal.{u}}
    (i : Initial F) (r : Witness.Hull.RootClosed F) (s : First F z) (nz : z ∉ F)
    (ef : ∀ t ∈ F, candidate t ∈ F) (px : 0 < x) (fx : x ∈ F)
    (al : Approaches F z l a) (ar : Approaches F z u' b)
    (lo : ∀ j, candidate (a j) < x) (hi : ∀ j, x < candidate (b j)) :
    Extends (candidate z) x := by
  apply simplest (canonical_good taylor_bounds z)
  constructor
  · rintro _ (rfl|⟨t,h,w,hw,rfl⟩)
    · exact px
    have p := option_iff.mp h
    have ht := s t p
    obtain ⟨n,rfl,g⟩ := moved al ht p.2 hw
    let P := C (⟨candidate t,ef t ht⟩ : F) * series (X-C (⟨t,ht⟩ : F)) n
    have he (y) : P.eval₂ F.subtype y = candidate t * T (y-t) n := by
      rw [show P = _ from rfl,eval₂_mul,series_eval,eval₂_sub,eval₂_X,eval₂_C,eval₂_C]; rfl
    rw [← he]
    change _ < F.subtype ⟨x,fx⟩
    rw [← eval₂_C (x := z)]
    apply polynomial_test i r s nz al
    filter_upwards [g] with j k
    rw [he,eval₂_C]
    by_cases pos : 0 < T (a j-t) n
    · exact (all_taylor k.1 n pos k.2).trans (lo j)
    exact (mul_nonpos_of_nonneg_of_nonpos (exponential.1 t).le (le_of_not_gt pos)).trans_lt px
  rintro _ ⟨t,h,w,hw,rfl⟩
  have p := option_iff.mp h
  have ht := s t p
  rw [lt_div_iff₀ hw.1]
  obtain ⟨n,rfl,g⟩ := reverse_moved ar ht p.2 hw
  let P := C (⟨x,fx⟩ : F) * series (C (⟨t,ht⟩ : F)-X) n
  have he (y) : P.eval₂ F.subtype y = x * T (t-y) n := by
    unfold P
    rw [eval₂_mul,series_eval,eval₂_sub,eval₂_X,eval₂_C,eval₂_C]; rfl
  rw [← he]
  change _ < F.subtype ⟨candidate t,ef t ht⟩
  rw [← eval₂_C (x := z)]
  apply polynomial_test i r s nz ar
  filter_upwards [g] with j k
  rw [he,eval₂_C]
  by_cases pos : 0 < T (t-b j) n
  · exact (mul_lt_mul_of_pos_right (hi j) pos).trans (all_taylor k.1 n pos k.2)
  exact (mul_nonpos_of_nonneg_of_nonpos px.le (le_of_not_gt pos)).trans_lt (exponential.1 t)

end Dissertation.Phase2.Compounds.Exponential
