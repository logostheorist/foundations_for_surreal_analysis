import SurrealAnalysis.Hulls.P2WitnessRational
import SurrealAnalysis.Theories.P2WitnessNames
import SurrealAnalysis.Exponential.GraphComparison
import Mathlib.ModelTheory.Definability

/-! The omega map on actual epsilon subfields. Sparse range, failure
of graph definability under the unary o-minimality test, and a
uniform, unique normalization shift. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Omega
open Dissertation.SurdReview Dissertation.B060 Dissertation.Phase2.Cuesta
open Dissertation.LeaderGraph Dissertation.GraphComparison Hull
open FirstOrder
variable {γ : Ordinal.{u}}

def W (x : epsField γ) : epsField γ :=
  ⟨omegaMap x.val,omega_closed (eps_omega_fixed γ) x.property⟩

theorem strict : StrictMono (@W γ) :=
  fun _ _ h => Dissertation.CutReview.om_strict (show ( _ : Surreal) < _ from h)

theorem positive (x : epsField γ) : 0 < W x := omega_pos x.val

theorem gap {x y : epsField γ} (l : x < y) : 2 * W x < W y := by
  have h := omega_multiple_lt (show x.val < y.val from l) 2
  rw [Nat.cast_ofNat,mul_comm] at h
  exact h

theorem between {x y : epsField γ} (l : W x < W y) :
    W x < 2 * W x ∧ 2 * W x < W y ∧ 2 * W x ∉ Set.range W := by
  have h : W x < 2 * W x := by rw [two_mul]; exact lt_add_of_pos_left _ (positive _)
  refine ⟨h,gap (strict.lt_iff_lt.mp l),?_⟩
  rintro ⟨z,k⟩
  exact (gap (strict.lt_iff_lt.mp (h.trans_eq k.symm))).ne k.symm

theorem infinite_range (γ : Ordinal.{u}) : (Set.range (@W γ)).Infinite := by
  haveI : Infinite (epsField γ) := Infinite.of_injective
    (fun n : ℕ => (n : epsField γ)) Nat.cast_injective
  exact Set.infinite_range_of_injective strict.injective

theorem no_interval {x y : epsField γ} (l : x < y) :
    ¬ Set.Ioo x y ⊆ Set.range (@W γ) := by
  intro h
  obtain ⟨a,xa,ay⟩ := exists_between l
  obtain ⟨b,ab,by'⟩ := exists_between ay
  obtain ⟨s,rfl⟩ := h ⟨xa,ay⟩
  obtain ⟨t,rfl⟩ := h ⟨xa.trans ab,by'⟩
  obtain ⟨p,q,r⟩ := between ab
  exact r (h ⟨xa.trans p,q.trans by'⟩)

def GraphSet {K : Type*} (f : K → K) := {x : Fin 2 → K | f (x 1) = x 0}

def UnaryMinimal (L : Language.{v,w}) (K : Type*) [L.Structure K] [Preorder K] :=
  ∀ (A : Set K) (S : Set K), A.Definable L {x : Fin 1 → K | x 0 ∈ S} →
    S.Finite ∨ ∃ a b : K, a < b ∧ Set.Ioo a b ⊆ S

theorem image_definable {K : Type*} {L : Language.{v,w}} [L.Structure K] {A : Set K}
    {f : K → K} (d : A.Definable L (GraphSet f)) :
    A.Definable L {x : Fin 1 → K | x 0 ∈ Set.range f} := by
  have e := d.image_comp (fun _ : Fin 1 => (0 : Fin 2))
  convert e using 1
  ext x
  constructor
  · rintro ⟨y,h⟩
    exact ⟨![x 0,y],h,funext fun i => congrArg x (Subsingleton.elim 0 i)⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨y 1,h⟩

theorem not_definable {L : Language.{v,w}} [L.Structure (epsField γ)]
    (o : UnaryMinimal L (epsField γ)) (A : Set (epsField γ)) :
    ¬ A.Definable L (GraphSet W) := by
  intro h
  rcases o A _ (image_definable h) with k|⟨_,_,l,r⟩
  · exact infinite_range γ k
  exact no_interval l r

def compare (x z r : epsField γ) := W (-r) < x * W z ∧ x * W z < W r

theorem normalization {x z : epsField γ} (h : 0 < x) :
    (∀ r, 0 < r → compare x z r) ↔ z.val = -ind x.val := by
  have p : 0 < x.val := h
  have l := normalized_tree (eps_omega_fixed γ) (x := x.val) (y := -z.val)
    x.property (by rw [length_neg]; exact z.property)
  rw [Normalized,neg_neg,abs_of_pos p,and_iff_right p.ne'] at l
  have e : Leader x.val (-z.val) ↔ z.val = -ind x.val := by
    rw [← neg_eq_iff_eq_neg,eq_comm (a := -z.val)]
    exact (ind_eq_iff p.ne').symm
  rw [← e,← l]
  exact ⟨fun f r hr q => f ⟨r,hr⟩ q,fun f r q => f _ r.property q⟩

theorem unique_shift {x : epsField γ} (h : 0 < x) :
    ∃! z, length z.val ≤ length x.val ∧ ∀ r, 0 < r → compare x z r := by
  have p : 0 < x.val := h
  have a : Leader x.val (ind x.val) := ind_spec p.ne'
  have b : length (-ind x.val) ≤ length x.val := by
    rw [length_neg]
    exact (leader_bound a).1.trans (leader_bound a).2
  refine ⟨⟨_,b.trans_lt x.property⟩,⟨b,(normalization h).mpr rfl⟩,?_⟩
  exact fun y k => Subtype.ext ((normalization h).mp k.2)

end Dissertation.Phase2.Witness.Omega
