import SurrealAnalysis.Games.P2GameCodes
import Mathlib.SetTheory.ZFC.Rank

/-! §2.1. The full value fibers are too large for sets, even after
quotienting the move labels. Code each form as the ordered pair of
sets of the recursive codes of its options, then restrict by the
actual ZF rank of this code. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Games
open SetTheory Ordinal
open scoped NaturalOps

theorem unbounded_forms (v : Game.{u}) (a : Ordinal.{u}) :
    ∃ x, formValue x = v ∧ a ≤ formBirthday x := by
  let t := a.toPGame
  refine ⟨form ((t + -t) + v.out),?_,?_⟩
  · change ((⟦t⟧ : Game) + -⟦t⟧) + (⟦v.out⟧ : Game) = v
    rw [add_neg_cancel,zero_add,Quotient.out_eq]
  change a ≤ ((t + -t) + v.out).birthday
  rw [PGame.birthday_add,PGame.birthday_add,PGame.birthday_neg,
    show t.birthday = a from PGame.birthday_ordinalToPGame _]
  exact ((Ordinal.le_add_right _ _).trans (add_le_nadd _ _)).trans
    ((Ordinal.le_add_right _ _).trans (add_le_nadd _ _))

theorem fibre_large (v : Game.{u}) : ¬Small.{u} {x // formValue x = v} := by
  intro h
  let f : {x // formValue x = v} → Ordinal.{u} := fun x => formBirthday x.val
  obtain ⟨x,p,l⟩ := unbounded_forms v (_root_.Order.succ (iSup f))
  exact (_root_.Order.lt_succ _).not_le (l.trans (Ordinal.le_iSup f ⟨x,p⟩))

def setCode (x : PGame.{u}) : ZFSet.{u} :=
  ZFSet.pair (ZFSet.range.{u,u} fun i => setCode (x.moveLeft i))
    (ZFSet.range.{u,u} fun i => setCode (x.moveRight i))
termination_by x
decreasing_by all_goals simp

theorem ranges {I J : Type u} (f : I → ZFSet.{u}) (g : J → ZFSet.{u}) :
    ZFSet.range.{u,u} f = ZFSet.range.{u,u} g ↔
      (∀ i, ∃ j, f i = g j) ∧ ∀ j, ∃ i, f i = g j := by
  constructor
  · intro e
    constructor
    · intro i
      have p : f i ∈ ZFSet.range.{u,u} f := ZFSet.mem_range.mpr (Set.mem_range_self _)
      rw [e,ZFSet.mem_range] at p
      exact p.imp fun _ h => h.symm
    intro j
    have p : g j ∈ ZFSet.range.{u,u} g := ZFSet.mem_range.mpr (Set.mem_range_self _)
    rwa [← e,ZFSet.mem_range] at p
  rintro ⟨p,q⟩
  ext x
  rw [ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (p i).imp fun _ h => h.symm
  rintro ⟨j,rfl⟩
  exact q j

theorem code_iff (x y : PGame.{u}) : setCode x = setCode y ↔ Identical x y := by
  induction x using PGame.moveRecOn generalizing y with
  | _ x l r =>
    rw [setCode,setCode.eq_1 y,ZFSet.pair_inj,ranges,ranges,Identical]
    simp only [l,r,and_assoc]

def zf : Form.{u} → ZFSet.{u} :=
  Quotient.lift setCode (fun x y => (code_iff x y).mpr)

theorem zf_injective : Function.Injective zf.{u} := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b => exact fun h => form_eq.mpr ((code_iff _ _).mp h)

theorem birthday_bound (x : PGame.{u}) : x.birthday ≤ (setCode x).rank := by
  induction x using PGame.moveRecOn with
  | _ x l r =>
    rw [setCode]
    have low (a b : ZFSet.{u}) : a.rank < (ZFSet.pair a b).rank ∧
        b.rank < (ZFSet.pair a b).rank := by
      have p : ({a,b} : ZFSet) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
      exact ⟨(ZFSet.rank_lt_of_mem (show a ∈ ({a,b} : ZFSet) by simp)).trans
        (ZFSet.rank_lt_of_mem p),(ZFSet.rank_lt_of_mem (show b ∈ ({a,b} : ZFSet) by simp)).trans
        (ZFSet.rank_lt_of_mem p)⟩
    apply le_of_not_gt
    intro h
    rcases PGame.lt_birthday_iff.mp h with ⟨i,k⟩|⟨i,k⟩
    · exact not_lt_of_ge k ((l i).trans_lt ((ZFSet.rank_lt_of_mem
        (ZFSet.mem_range.mpr (Set.mem_range_self i))).trans (low _ _).1))
    exact not_lt_of_ge k ((r i).trans_lt ((ZFSet.rank_lt_of_mem
      (ZFSet.mem_range.mpr (Set.mem_range_self i))).trans (low _ _).2))

def rank (x : Form.{u}) := (zf x).rank

theorem small_rank (a : Ordinal.{u}) : Small.{u} {x // rank x ≤ a} := by
  haveI := small_form_stage a
  apply small_subset (s := FormStage a)
  intro x h
  apply formStage_iff.mpr
  refine le_trans ?_ (show rank x ≤ a from h)
  induction x using Quotient.inductionOn with
  | _ g => exact birthday_bound g

theorem scott_actual (v : Game.{u}) : Small.{u} (scott rank v) := scott_small rank small_rank v

def zfValue (v : Game.{u}) : ZFSet.{u} :=
  letI := scott_actual v
  ZFSet.range.{u,u} (fun i => zf ((equivShrink.{u} (scott rank v)).symm i).val)

theorem mem_zfValue (v : Game.{u}) (x : Form.{u}) :
    zf x ∈ zfValue v ↔ x ∈ scott rank v := by
  letI := scott_actual v
  let e := equivShrink.{u} (scott rank v)
  rw [zfValue,ZFSet.mem_range]
  constructor
  · rintro ⟨i,h⟩
    exact zf_injective h ▸ (e.symm i).property
  intro h
  exact ⟨e ⟨x,h⟩,congrArg zf (congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩))⟩

theorem zfValue_injective : Function.Injective zfValue.{u} := by
  intro v w h
  apply scott_injective rank
  ext x
  rw [← mem_zfValue,h,mem_zfValue]

theorem projected (S : Set Form.{u}) [Small.{u} S] : Small.{u} (formValue '' S) :=
  small_image _ _

theorem scott_union (V : Set Game.{u}) [Small.{u} V] :
    Small.{u} (⋃ v : V, scott rank v.val) := by
  haveI : ∀ v : V, Small.{u} (scott rank v.val) := fun _ => scott_actual _
  exact small_iUnion _

end Dissertation.Phase2.Games
