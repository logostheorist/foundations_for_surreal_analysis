import SurrealAnalysis.Games.P2GameStages

/-! Small representatives for value classes. Relative universes model
the set/Class distinction without a Class of Classes. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory
universe u

theorem Identical.birthday {x y : PGame.{u}} (h : Identical x y) :
    x.birthday = y.birthday := by
  induction x using PGame.moveRecOn generalizing y with
  | _ x l r =>
    rw [Identical] at h
    obtain ⟨a,b,c,d⟩ := h
    apply le_antisymm <;> apply le_of_not_gt <;> intro bad
    · rcases PGame.lt_birthday_iff.mp bad with ⟨i,hi⟩ | ⟨i,hi⟩
      · obtain ⟨j,hj⟩ := a i
        exact (not_le_of_gt (PGame.birthday_moveLeft_lt j)) (hi.trans_eq (l i hj))
      · obtain ⟨j,hj⟩ := c i
        exact (not_le_of_gt (PGame.birthday_moveRight_lt j)) (hi.trans_eq (r i hj))
    · rcases PGame.lt_birthday_iff.mp bad with ⟨j,hj⟩ | ⟨j,hj⟩
      · obtain ⟨i,hi⟩ := b j
        exact (not_le_of_gt (PGame.birthday_moveLeft_lt i)) (hj.trans_eq (l i hi).symm)
      · obtain ⟨i,hi⟩ := d j
        exact (not_le_of_gt (PGame.birthday_moveRight_lt i)) (hj.trans_eq (r i hi).symm)

def formBirthday : Form.{u} → Ordinal.{u} :=
  Quotient.lift PGame.birthday (fun _ _ h => Identical.birthday h)

def formValue : Form.{u} → Game.{u} :=
  Quotient.lift (fun x => (⟦x⟧ : Game)) fun _ _ h =>
    PGame.equiv_iff_game_eq.mp (Identical.equiv h)

theorem formStage_iff {α : Ordinal.{u}} {x : Form.{u}} :
    x ∈ FormStage α ↔ formBirthday x ≤ α := by
  constructor
  · rintro ⟨g,h,rfl⟩
    exact h
  · induction x using Quotient.inductionOn with
    | _ g => exact fun h => ⟨g,h,rfl⟩

/-- The set of all forms at the least possible formal birthday for a value. -/
def minimalForms (v : Game.{u}) : Set Form.{u} :=
  {g | formValue g = v ∧ formBirthday g = v.birthday}

theorem minimalForms_nonempty (v : Game.{u}) : (minimalForms v).Nonempty := by
  obtain ⟨g,h,k⟩ := Game.birthday_eq_pGameBirthday v
  exact ⟨form g,h,k⟩

theorem minimalForms_small (v : Game.{u}) : Small.{u} (minimalForms v) := by
  haveI := small_form_stage v.birthday
  exact small_subset (s := FormStage v.birthday)
    (show minimalForms v ⊆ FormStage v.birthday from fun _ h => formStage_iff.mpr h.2.le)

theorem minimalForms_injective : Function.Injective minimalForms.{u} := by
  intro v w h
  obtain ⟨g,hg⟩ := minimalForms_nonempty v
  have hw : g ∈ minimalForms w := h ▸ hg
  exact hg.1.symm.trans hw.1

/-- The set-theoretic rank variant of the same construction. Its input rank
must have small stages, as holds for ranks on sets in the cumulative hierarchy. -/
def scott (rank : Form.{u} → Ordinal.{u}) (v : Game.{u}) : Set Form.{u} :=
  {g | formValue g = v ∧ rank g = sInf (rank '' {h | formValue h = v})}

theorem scott_nonempty (rank : Form.{u} → Ordinal.{u}) (v : Game.{u}) :
    (scott rank v).Nonempty := by
  obtain ⟨g,hg⟩ := minimalForms_nonempty v
  have h : (rank '' {h | formValue h = v}).Nonempty := ⟨_,g,hg.1,rfl⟩
  obtain ⟨f,hf,he⟩ := csInf_mem h
  exact ⟨f,hf,he⟩

theorem scott_small (rank : Form.{u} → Ordinal.{u})
    (small : ∀ α, Small.{u} {g // rank g ≤ α}) (v : Game.{u}) :
    Small.{u} (scott rank v) := by
  let a := sInf (rank '' {h | formValue h = v})
  haveI := small a
  exact small_of_injective (f := fun g : scott rank v =>
    (⟨g.val,g.property.2.le⟩ : {g // rank g ≤ a}))
    (fun _ _ h => Subtype.ext (congrArg (fun t : {g // rank g ≤ a} => t.val) h))

theorem scott_injective (rank : Form.{u} → Ordinal.{u}) : Function.Injective (scott rank) := by
  intro v w h
  obtain ⟨g,hg⟩ := scott_nonempty rank v
  have hw : g ∈ scott rank w := h ▸ hg
  exact hg.1.symm.trans hw.1

/-- Arbitrary small sets of values may be used for the two sides of a form,
using one representative per value. The resulting object has formal options
and therefore satisfies the descending game condition. -/
theorem realize_sets (L R : Set Game.{u}) [Small.{u} L] [Small.{u} R] :
    ∃ g : PGame.{u},
      (∀ v, v ∈ L ↔ ∃ i, (⟦g.moveLeft i⟧ : Game) = v) ∧
      (∀ v, v ∈ R ↔ ∃ i, (⟦g.moveRight i⟧ : Game) = v) := by
  let e := equivShrink.{u} L
  let d := equivShrink.{u} R
  let g : PGame.{u} := .mk (Shrink.{u} L) (Shrink.{u} R)
    (fun i => (e.symm i).val.out) (fun j => (d.symm j).val.out)
  refine ⟨g, fun v => ?_, fun v => ?_⟩
  · constructor
    · exact fun h => ⟨e ⟨v,h⟩, (e.symm (e ⟨v,h⟩)).val.out_eq.trans
        (congrArg Subtype.val (e.symm_apply_apply ⟨v,h⟩))⟩
    · rintro ⟨i,rfl⟩
      exact (e.symm i).val.out_eq.symm ▸ (e.symm i).property
  · constructor
    · exact fun h => ⟨d ⟨v,h⟩, (d.symm (d ⟨v,h⟩)).val.out_eq.trans
        (congrArg Subtype.val (d.symm_apply_apply ⟨v,h⟩))⟩
    · rintro ⟨j,rfl⟩
      exact (d.symm j).val.out_eq.symm ▸ (d.symm j).property

end Dissertation.Phase2.Games
