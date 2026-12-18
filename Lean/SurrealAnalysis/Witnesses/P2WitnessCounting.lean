import SurrealAnalysis.Witnesses.P2WitnessClosure
import Mathlib.ModelTheory.Encoding

/-! Syntax and finite tuple counts for the local size hypothesis.
Both sorts of symbols of the language live in the same universe
as the small stage codes. The ambient type itself may be larger. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Count
open FirstOrder FirstOrder.Language Cardinal
variable {L : Language.{u,u}} {κ : Cardinal.{u}}

theorem sigma {I : Type u} {F : I → Type u} (k : ℵ₀ ≤ κ) (i : #I ≤ κ)
    (h : ∀ j, #(F j) ≤ κ) : #(Σ j,F j) ≤ κ := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) h).trans ?_
  rw [sum_const']
  exact (mul_le_mul' i le_rfl).trans (mul_eq_self k).le

theorem countable_sigma {F : ℕ → Type u} (k : ℵ₀ ≤ κ)
    (h : ∀ j, #(F j) ≤ κ) : #(Σ j,F j) ≤ κ := by
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => κ) h).trans ?_
  rw [sum_const,mk_nat,lift_aleph0,lift_uzero]
  exact (mul_le_mul' k le_rfl).trans (mul_eq_self k).le

theorem formula (k : ℵ₀ ≤ κ) (l : L.card ≤ κ) (m n : ℕ) :
    #(L.Formula (Fin m ⊕ Fin n)) ≤ κ := by
  let α := Fin m ⊕ Fin n
  have e : Function.Injective (fun p : L.Formula α => (⟨0,p⟩ : Σ n,L.BoundedFormula α n)) :=
    fun _ _ h => by cases h; rfl
  refine (mk_le_of_injective e).trans (BoundedFormula.card_le.trans (max_le k ?_))
  rw [lift_uzero]
  have a : Cardinal.lift.{u} #α ≤ ℵ₀ := by simpa only [lift_aleph0] using
    (lift_le.{u}.mpr (mk_le_aleph0 (α := α)))
  exact (add_le_add (a.trans k) l).trans (add_eq_self k).le

theorem matrices (k : ℵ₀ ≤ κ) (l : L.card ≤ κ) : #(Matrix L) ≤ κ := by
  let I := Σ m n : ℕ, L.Formula (Fin m ⊕ Fin n)
  let π : I → Matrix L := fun q => ⟨q.1,q.2.1,q.2.2⟩
  have s : Function.Surjective π := fun q => ⟨⟨q.params,q.outputs,q.formula⟩,rfl⟩
  exact (mk_le_of_surjective s).trans (countable_sigma k fun m =>
    countable_sigma k fun n => formula k l m n)

theorem operations (l : L.card ≤ κ) : #(Σ n,L.Functions n) ≤ κ :=
  (mk_le_of_injective (show Function.Injective
    (fun i : (Σ n,L.Functions n) => (Sum.inl i : L.Symbols)) from Sum.inl_injective)).trans l

theorem valuations {X : Type u} (k : ℵ₀ ≤ κ) (h : #X ≤ κ) (n : ℕ) :
    #(Fin n → X) ≤ κ := by
  rw [mk_arrow,mk_fin,lift_natCast,lift_uzero]
  exact power_nat_le_max.trans (max_le h k)

abbrev Questions (L : Language.{u,u}) (X : Type u) :=
  (Σ q : Matrix L, Fin q.params → X) ⊕ (Σ f : (Σ n,L.Functions n), Fin f.1 → X)

theorem questions {X : Type u} (k : ℵ₀ ≤ κ) (l : L.card ≤ κ) (h : #X ≤ κ) :
    #(Questions L X) ≤ κ := by
  unfold Questions
  rw [mk_sum,lift_id,lift_id]
  exact (add_le_add (sigma k (matrices k l) (fun _ => valuations k h _))
    (sigma k (operations l) (fun _ => valuations k h _))).trans (add_eq_self k).le

end Dissertation.Phase2.Witness.Count
