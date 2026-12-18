import SurrealAnalysis.Tameness.Convergence

/-! For bounded level classes, include the empty class and both infinities. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

variable {X : Set Surreal.{u}} {H : Ordinal.{u} → Ordinal.{u}}
def Down (f : Ordinal.{u} → Surreal.{u}) := ∀ t, ∃ i, ∀ j ≥ i, f j < t
def Up (f : Ordinal.{u} → Surreal.{u}) := ∀ t, ∃ i, ∀ j ≥ i, t < f j
def Converges (f : Ordinal.{u} → Surreal.{u}) :=
  (∃ a, OrderLimit f a) ∨ Down f ∨ Up f

theorem sup_off (h : Final H) :
    Down (fun j => S X (H j)) ↔ X = ∅ := by
  constructor
  · intro d
    apply Set.eq_empty_of_forall_not_mem
    intro x hx
    obtain ⟨i,hi⟩ := d (x - 1)
    obtain ⟨k,hk⟩ := eventual_comparison h X (x - 1)
    exact (hi (max i k) (le_max_left _ _)).not_le
      (((hk _ (le_max_right _ _)).1.mpr ⟨x,hx,sub_lt_self x zero_lt_one⟩).le)
  · rintro rfl t
    obtain ⟨i,hi⟩ := eventual_comparison h ∅ t
    refine ⟨i,fun j hj => lt_of_le_of_ne (le_of_not_gt fun b => ?_) (hi j hj).2.symm⟩
    obtain ⟨_,f,_⟩ := (hi j hj).1.mp b
    exact f

theorem sup_on (h : Final H) :
    Up (fun j => S X (H j)) ↔ ¬ BddAbove X := by
  constructor
  · rintro d ⟨t,b⟩
    obtain ⟨i,hi⟩ := d t
    obtain ⟨k,hk⟩ := eventual_comparison h X t
    exact Endpoints.complement.mpr b ((hk (max i k) (le_max_right _ _)).1.mp
      (hi _ (le_max_left _ _)))
  · intro un t
    obtain ⟨i,hi⟩ := eventual_comparison h X t
    exact ⟨i,fun j hj => (hi j hj).1.mpr (Classical.byContradiction fun n =>
      un ⟨t,Endpoints.complement.mp n⟩)⟩

theorem extended (h : Final H) (lo : BddBelow X) (hi : BddAbove X) :
    (Converges (fun j => S X (H j)) ∧ Converges (fun j => M X (H j))) ↔
      X = ∅ ∨ ((∃ a, IsLUB X a) ∧ ∃ b, IsGLB X b) := by
  have bound : BddAbove (reflected X) := by
    obtain ⟨t,b⟩ := lo
    refine ⟨-t,fun x hx => ?_⟩
    simpa only [neg_neg] using neg_le_neg (b (show -x ∈ X from hx))
  constructor
  · rintro ⟨s,m⟩
    rcases s with ⟨a,p⟩|d|u
    · rcases m with ⟨b,q⟩|d|u
      · exact Or.inr ⟨⟨a,(sup_limit h).mp p⟩,b,(inf_limit h).mp q⟩
      · apply False.elim
        apply ((sup_on h).mp _ bound)
        intro t
        obtain ⟨i,k⟩ := d (-t)
        exact ⟨i,fun j hj => neg_lt_neg_iff.mp (k j hj)⟩
      · left
        have e : reflected X = ∅ := by
          apply (sup_off h).mp
          intro t
          obtain ⟨i,k⟩ := u (-t)
          exact ⟨i,fun j hj => neg_lt_neg_iff.mp (k j hj)⟩
        apply Set.eq_empty_of_forall_not_mem
        intro x hx
        have f : -x ∈ reflected X := show - -x ∈ X by simpa using hx
        rw [e] at f
        exact f
    · exact Or.inl ((sup_off h).mp d)
    · exact ((sup_on h).mp u hi).elim
  · rintro (rfl|⟨⟨a,p⟩,b,q⟩)
    · refine ⟨.inr (.inl ((sup_off h).mpr rfl)),.inr (.inr ?_)⟩
      intro t
      obtain ⟨i,k⟩ := (sup_off (X := reflected ∅) h).mpr rfl (-t)
      exact ⟨i,fun j hj => by simpa only [neg_neg] using neg_lt_neg (k j hj)⟩
    · exact ⟨.inl ⟨a,(sup_limit h).mpr p⟩,.inl ⟨b,(inf_limit h).mpr q⟩⟩
end Dissertation.B025
