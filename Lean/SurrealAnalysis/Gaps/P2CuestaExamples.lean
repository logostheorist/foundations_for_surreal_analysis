import SurrealAnalysis.Gaps.P2CuestaOperators
import SurrealAnalysis.Uniformity.ConsequencesOfCuts

/-! §2.4.2. A two-endpoint section of an early tree, and a set of
negative reciprocals whose least upper bound in the completion is a gap. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length length_zero length_neg length_ordinal numericBirthdays)
open Dissertation.B025 Dissertation.SurdReview
open Ordinal (toSurreal omega0)
open SetTheory
variable {x : Surreal.{u}}

theorem one_length : length (1 : Surreal.{u}) = 1 := by rw [← emb_unit,length_ordinal]

theorem day_two_prior :
    prior (2 : Ordinal.{u}) = {(-1 : Surreal.{u}),0,1} := by
  ext x
  rw [mem_prior,← Ordinal.succ_one,Order.lt_succ_iff]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro h
    rcases lt_trichotomy x 0 with l|e|r
    · exact .inl (neg_eq_iff_eq_neg.mp (positive_day_one (neg_pos.mpr l)
        (by rw [length_neg,one_length]; exact h)))
    · exact .inr (.inl e)
    · exact .inr (.inr (positive_day_one r (by rw [one_length]; exact h)))
  · rintro (rfl|rfl|rfl) <;> simp [length_neg,one_length]

theorem interior_length (p : 0 < x) (q : x < 1) : 2 ≤ length x := by
  apply le_of_not_gt
  intro h
  change length x < 2 at h
  rw [← Ordinal.succ_one,Order.lt_succ_iff,← one_length] at h
  exact q.ne (positive_day_one p h)

theorem half_length : length (1/2 : Surreal.{u}) = 2 := by
  have h : (1/2 : Surreal.{u}) = Surreal.powHalf 1 := by
    apply (div_eq_iff (two_ne_zero : (2 : Surreal.{u}) ≠ 0)).mpr
    rw [mul_comm]
    exact (Surreal.double_powHalf_succ_eq_powHalf 0).symm
  refine le_antisymm ?_ (interior_length (half_pos zero_lt_one) (half_lt_self zero_lt_one))
  rw [h]
  exact csInf_le' (s := numericBirthdays (Surreal.powHalf 1))
    ⟨⟨_,PGame.numeric_powHalf 1⟩,rfl,PGame.birthday_half⟩

theorem half_section :
    let A : Sides.{u} := ⟨{-1,0},{1}⟩
    SectionAt 2 A ∧ Presents A (1/2) ∧ IsGreatest A.L 0 ∧ IsLeast A.R 1 := by
  intro A
  have h : Between A (1/2) := by
    simp [Between,A]
    norm_num
  refine ⟨⟨separated h,?_⟩,⟨h,fun y b => ?_⟩,⟨by simp [A],?_⟩,⟨rfl,?_⟩⟩
  · intro y
    rw [← mem_prior,day_two_prior]
    simp [A,or_assoc]
  · rw [half_length]
    exact interior_length (b.1 0 (by simp [A])) (b.2 1 rfl)
  · intro y hy
    rcases hy with rfl|rfl
    · exact (neg_lt_zero.mpr zero_lt_one).le
    · exact le_rfl
  · rintro _ rfl
    exact le_rfl

def negativeReciprocal (n : ℕ) : Surreal.{u} := -(1 / ((n : Surreal) + 1))
def negativeSet : Set Surreal.{u} := Set.range negativeReciprocal

theorem negative_strict (n : ℕ) :
    negativeReciprocal.{u} n < negativeReciprocal (n+1) := by
  unfold negativeReciprocal
  rw [Nat.cast_succ]
  exact neg_lt_neg (one_div_lt_one_div_of_lt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    (lt_add_of_pos_right _ zero_lt_one))

theorem omega_upper :
    -(1 / toSurreal omega0) < (0 : Surreal.{u}) ∧
    ∀ x ∈ negativeSet.{u}, x < -(1 / toSurreal omega0) := by
  refine ⟨neg_lt_zero.mpr (one_div_pos.mpr ?_),?_⟩
  · simpa using Dissertation.CutReview.finite_lt.{u} 0
  · rintro _ ⟨n,rfl⟩
    have h := Dissertation.CutReview.finite_lt.{u} (n+1)
    rw [Nat.cast_succ] at h
    exact neg_lt_neg (one_div_lt_one_div_of_lt
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) h)

/-- A small set with no largest element cannot have a surreal supremum. -/
theorem no_supremum (S : Set Surreal.{u}) [Small.{u} S]
    (inc : ∀ x ∈ S, ∃ y ∈ S, x < y) (s : Surreal.{u}) : ¬ IsLUB S s := by
  intro h
  let A : Sides.{u} := ⟨S,{s}⟩
  have sep : Separated A := by
    intro x hx z hz
    rw [show z = s from hz]
    obtain ⟨y,hy,p⟩ := inc x hx
    exact p.trans_le (h.1 hy)
  letI : Small.{u} A.L := inferInstanceAs (Small.{u} S)
  letI : Small.{u} A.R := inferInstanceAs (Small.{u} ({s} : Set Surreal.{u}))
  obtain ⟨z,q,_⟩ := small_value sep
  exact (q.1.2 s rfl).not_le (h.2 fun _ hk => (q.1.1 _ hk).le)

theorem negative_no_supremum (s : Surreal.{u}) : ¬ IsLUB negativeSet s := by
  letI : Small.{u} negativeSet.{u} := small_range _
  apply no_supremum _ _ s
  rintro _ ⟨n,rfl⟩
  exact ⟨_,⟨n+1,rfl⟩,negative_strict n⟩

def upperSection (S : Set Surreal.{u}) : Sides.{u} :=
  ⟨(upperBounds S)ᶜ,upperBounds S⟩

theorem negative_gap : OrdinaryGap (upperSection negativeSet.{u}) := by
  have upper : -(1 / toSurreal omega0) ∈ upperBounds negativeSet.{u} :=
    fun _ h => (omega_upper.2 _ h).le
  refine ⟨?_,fun x => (em (x ∈ upperBounds negativeSet)).symm,?_,⟨_,upper⟩,?_,?_⟩
  · intro x hx y hy
    exact lt_of_not_ge fun h => hx (fun _ k => (hy k).trans h)
  · exact ⟨negativeReciprocal 0,fun h => (negative_strict 0).not_le (h ⟨1,rfl⟩)⟩
  · rintro ⟨a,ha,hg⟩
    apply ha
    rintro _ ⟨n,rfl⟩
    exact hg (show negativeReciprocal n ∉ upperBounds negativeSet from
      fun h => (negative_strict n).not_le (h ⟨n+1,rfl⟩))
  · exact fun ⟨s,h⟩ => negative_no_supremum s h

theorem upper_class_large :
    ¬ Small.{u} {t : Surreal.{u} | (∀ x ∈ negativeSet, x < t) ∧ t < 0} := by
  let A : Sides.{u} := ⟨negativeSet,{0}⟩
  let a : Surreal.{u} := -(1 / toSurreal omega0)
  have h : Between A a :=
    ⟨omega_upper.2,fun t e => (show t = 0 from e).symm ▸ omega_upper.1⟩
  obtain ⟨b,l,r⟩ := dense (show a < 0 from omega_upper.1)
  have k : Between A b :=
    ⟨fun _ e => (h.1 _ e).trans l,fun t e => (show t = 0 from e).symm ▸ r⟩
  simpa [realizations,Between,A] using proper_interval h k l

end Dissertation.Phase2.Cuesta
