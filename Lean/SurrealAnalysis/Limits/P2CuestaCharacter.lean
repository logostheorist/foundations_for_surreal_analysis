import SurrealAnalysis.Gaps.P2CuestaLimits

/-! The length obstruction for nontrivial convergent sequences, using
coinitial character at zero in the positive cone of an ordered field. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Cardinal

def CoinitialAtZero {K : Type u} [LinearOrderedField K] (S : Set K) : Prop :=
  (∀ x ∈ S, 0 < x) ∧ ∀ ε > 0, ∃ x ∈ S, x < ε

def Character (K : Type u) [LinearOrderedField K] (κ : Cardinal.{u}) : Prop :=
  IsLeast {c | ∃ S : Set K, CoinitialAtZero S ∧ #S = c} κ

theorem character_bound {K : Type u} [LinearOrderedField K] {κ : Cardinal.{u}}
    (ch : Character K κ) {α : Ordinal.{u}} (f : α.toType → K) (a : K)
    (conv : ∀ ε > 0, ∃ i, ∀ j ≥ i, |f j - a| < ε)
    (nontrivial : ¬ ∃ i, ∀ j ≥ i, f j = a) : κ.ord ≤ α := by
  let I := {j | f j ≠ a}
  let S := (fun j => |f j-a|) '' I
  have small : #S ≤ α.card := by
    have e := Ordinal.card_type (α := α.toType) (· < ·)
    rw [Ordinal.type_toType] at e
    rw [e]
    exact mk_image_le.trans (mk_subtype_le _)
  have h : CoinitialAtZero S := by
    constructor
    · rintro _ ⟨j,hj,rfl⟩
      exact abs_pos.mpr (sub_ne_zero.mpr hj)
    · intro ε pos
      obtain ⟨i,hi⟩ := conv ε pos
      have ex : ∃ j ≥ i, f j ≠ a := by
        by_contra! h
        exact nontrivial ⟨i,h⟩
      obtain ⟨j,hj,ne⟩ := ex
      exact ⟨_,⟨j,ne,rfl⟩,hi j hj⟩
  exact le_of_not_gt (fun lt => (Cardinal.lt_ord.mp lt).not_le ((ch.2 ⟨S,h,rfl⟩).trans small))

theorem ordinal_character :
    CoinitialAtZero (Set.range reciprocals.{u}) ∧
    ∀ S : Set Surreal.{u}, CoinitialAtZero S → ¬ Small.{u} S := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact reciprocal_example.1 i
  · intro ε he
    obtain ⟨i,hi⟩ := reciprocal_zero ε he
    have h := hi i le_rfl
    rw [sub_zero,abs_of_pos (reciprocal_example.1 _)] at h
    exact ⟨_,⟨i,rfl⟩,h⟩
  · intro S h sm
    obtain ⟨ε,p,q⟩ := small_lower S h.1
    obtain ⟨x,hx,l⟩ := h.2 ε p
    exact l.not_le (q x hx).le

end Dissertation.Phase2.Cuesta
