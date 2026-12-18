import SurrealAnalysis.Games.P2GameForms

/-! Size of game stages. Collapse repetitions and arbitrary move labels by
recursive form identity before taking the quotient to game values. -/

noncomputable section
namespace Dissertation.Phase2.Games
open SetTheory Ordinal
open scoped NaturalOps
universe u

def formSetoid : Setoid PGame.{u} :=
  ⟨Identical, Identical.refl, Identical.symm, Identical.trans⟩

abbrev Form := Quotient formSetoid.{u}

def form (g : PGame.{u}) : Form.{u} := Quotient.mk formSetoid g

theorem form_eq {g h : PGame.{u}} : form g = form h ↔ Identical g h :=
  @Quotient.eq _ formSetoid g h

def FormStage (α : Ordinal.{u}) : Set Form.{u} := {x | ∃ g, Stage α g ∧ form g = x}

def rep {α : Ordinal.{u}} (x : FormStage α) : PGame.{u} := x.property.choose

theorem rep_stage {α : Ordinal.{u}} (x : FormStage α) : Stage α (rep x) :=
  x.property.choose_spec.1

theorem rep_form {α : Ordinal.{u}} (x : FormStage α) : form (rep x) = x.val :=
  x.property.choose_spec.2

abbrev Earlier (α : Ordinal.{u}) := Σ β : Set.Iio α, FormStage β.val

def encode {α : Ordinal.{u}} (g : PGame.{u}) (h : g.birthday < α) : Earlier α :=
  ⟨⟨_,h⟩, form g, g, le_refl g.birthday, rfl⟩

theorem encode_identical {α : Ordinal.{u}} {g h : PGame.{u}}
    {hg : g.birthday < α} {hh : h.birthday < α}
    (e : encode g hg = encode h hh) : Identical g h :=
  form_eq.mp (congrArg (fun x : Earlier α => x.2.val) e)

def leftCodes {α : Ordinal.{u}} (x : FormStage α) : Set (Earlier α) :=
  Set.range fun i => encode ((rep x).moveLeft i) ((PGame.birthday_moveLeft_lt i).trans_le (rep_stage x))

def rightCodes {α : Ordinal.{u}} (x : FormStage α) : Set (Earlier α) :=
  Set.range fun i => encode ((rep x).moveRight i) ((PGame.birthday_moveRight_lt i).trans_le (rep_stage x))

theorem code_injective (α : Ordinal.{u}) :
    Function.Injective (fun x : FormStage α => (leftCodes x, rightCodes x)) := by
  intro x y h
  obtain ⟨hl,hr⟩ := Prod.mk.inj h
  apply Subtype.ext
  rw [← rep_form x, ← rep_form y, form_eq, Identical]
  refine ⟨fun i => ?_, fun j => ?_, fun i => ?_, fun j => ?_⟩
  · have e : encode ((rep x).moveLeft i) ((PGame.birthday_moveLeft_lt i).trans_le
        (rep_stage x)) ∈ leftCodes x := ⟨i,rfl⟩
    rw [hl] at e
    obtain ⟨j,hj⟩ := e
    exact ⟨j,encode_identical hj.symm⟩
  · have e : encode ((rep y).moveLeft j) ((PGame.birthday_moveLeft_lt j).trans_le
        (rep_stage y)) ∈ leftCodes y := ⟨j,rfl⟩
    rw [← hl] at e
    obtain ⟨i,hi⟩ := e
    exact ⟨i,encode_identical hi⟩
  · have e : encode ((rep x).moveRight i) ((PGame.birthday_moveRight_lt i).trans_le
        (rep_stage x)) ∈ rightCodes x := ⟨i,rfl⟩
    rw [hr] at e
    obtain ⟨j,hj⟩ := e
    exact ⟨j,encode_identical hj.symm⟩
  · have e : encode ((rep y).moveRight j) ((PGame.birthday_moveRight_lt j).trans_le
        (rep_stage y)) ∈ rightCodes y := ⟨j,rfl⟩
    rw [← hr] at e
    obtain ⟨i,hi⟩ := e
    exact ⟨i,encode_identical hi⟩

theorem small_form_stage (α : Ordinal.{u}) : Small.{u} (FormStage α) := by
  refine wellFounded_lt.induction (C := fun γ : Ordinal.{u} => Small.{u} (FormStage γ)) α ?_
  intro γ ih
  haveI : ∀ β : Set.Iio γ, Small.{u} (FormStage β.val) :=
    fun β => ih _ (Set.mem_Iio.mp β.property)
  exact small_of_injective (code_injective γ)

theorem small_value_stage (α : Ordinal.{u}) : Small.{u} (ValueStage α) := by
  let f : FormStage α → ValueStage α :=
    fun x => ⟨⟦rep x⟧, rep x, rep_stage x, rfl⟩
  haveI := small_form_stage α
  apply small_of_surjective (f := f)
  rintro ⟨v,g,hg,rfl⟩
  let x : FormStage α := ⟨form g, g, hg, rfl⟩
  refine ⟨x, Subtype.ext ?_⟩
  exact PGame.equiv_iff_game_eq.mp (form_eq.mp (rep_form x)).equiv

theorem small_strict (α : Ordinal.{u}) :
    Small.{u} {x : Game.{u} // x.birthday < α} := by
  haveI := small_value_stage α
  let f : {x : Game.{u} // x.birthday < α} → ValueStage α :=
    fun x => ⟨x.val,(valueStage_iff _ _).mpr x.property.le⟩
  exact small_of_injective (f := f) (fun _ _ h => Subtype.ext (congrArg (fun z : ValueStage α => z.val) h))

theorem finite_birthday_sum {v w : Game.{u}} (hv : v.birthday < omega0)
    (hw : w.birthday < omega0) : (v+w).birthday < omega0 := by
  refine sum_strict ?_ hv hw
  intro a b ha hb
  obtain ⟨m,rfl⟩ := lt_omega0.mp ha
  obtain ⟨n,rfl⟩ := lt_omega0.mp hb
  rw [nadd_nat, ← Nat.cast_add]
  exact nat_lt_omega0 _

end Dissertation.Phase2.Games
