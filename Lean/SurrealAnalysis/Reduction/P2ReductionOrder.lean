import SurrealAnalysis.Reduction.ChainExamples
import SurrealAnalysis.Majorants.P2SignInitial

/-! §2.5. Admissible pairs, their quotient by first coordinate, and
the strict order inherited from the two reduction rules. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Reduction
open Ordinal Dissertation.B049 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_ordinal)
open Dissertation.ChainReview
local notation "ι" => Ordinal.toSurreal
variable {x y z : Surreal.{u}} {p q r : Pair.{u}}

def Below (x y : Surreal.{u}) := x < y ∧ alpha x = alpha y

theorem irrefl (p : Pair.{u}) : ¬ Red p p := fun h => lt_irrefl _ h.1

theorem trans (hq : Allowed q) (hr : Allowed r) (a : Red p q) (b : Red q r) : Red p r := by
  have e := (reduction_iff hq).mp a
  have f := (reduction_iff hr).mp b
  exact (reduction_iff hr).mpr ⟨e.1.trans f.1,e.2.trans f.2⟩

abbrev Admissible := {p : Pair.{u} // Allowed p}

theorem strict : IsStrictOrder Admissible.{u} (fun p q => Red p.val q.val) :=
  { irrefl := fun _ => irrefl _, trans := fun _ q r => trans q.property r.property }

theorem first_rule (l : x < y) (h : ¬ ∃ a, y = ι a) :
    SharedMinus x y ↔ alpha x = alpha y := by
  rw [shared_cell l]
  constructor
  · intro n
    exact (mono l.le).antisymm (least (le_of_not_ge (fun w => n ⟨_,major _,w⟩)))
  rintro e ⟨a,u,v⟩
  exact h ⟨a,(v.antisymm ((major _).trans (toSurreal.monotone (e ▸ least u : alpha y ≤ a)))).symm⟩

theorem second_implies_first (l : x < y) (h : ¬ ∃ a, y = ι a) (f : Follows x y) :
    SharedMinus x y := (first_rule l h).mpr (follows_same l f)

theorem split :
    Red p q ↔ (p.1 < q.1 ∧ SharedMinus p.1 q.1) ∨
      (p.1 < q.1 ∧ (∃ i, q.1 = ι i) ∧ Follows p.1 q.1 ∧ ¬ B045.dyadic q.2) := by
  constructor
  · rintro ⟨l,h|h⟩
    · exact .inl ⟨l,h⟩
    by_cases t : ∃ i, q.1 = ι i
    · exact .inr ⟨l,t,h⟩
    exact .inl ⟨l,second_implies_first l t h.1⟩
  rintro (⟨l,h⟩|⟨l,_,h⟩)
  · exact ⟨l,.inl h⟩
  exact ⟨l,.inr h⟩

def repr (x : Surreal.{u}) : Admissible.{u} :=
  ⟨(x,1/3),by exact ⟨by change (1:ℝ)/3 ≠ 0; norm_num,fun _ _ => third⟩⟩

def E : Setoid Admissible.{u} := Setoid.ker (fun p => p.val.1)

theorem stated_E (p q : Admissible.{u}) :
    E.r p q ↔ p.val.1 = q.val.1 ∧ (∀ i, p.val.1 = ι i →
      ¬ B045.dyadic p.val.2 ∧ ¬ B045.dyadic q.val.2) := by
  change p.val.1 = q.val.1 ↔ _
  exact ⟨fun e => ⟨e,fun i h => ⟨p.2.2 i h,q.2.2 i (e.symm.trans h)⟩⟩,And.left⟩

def project : Quotient E.{u} ≃ Surreal.{u} where
  toFun := Quotient.lift (fun p => p.val.1) (fun _ _ h => h)
  invFun x := Quotient.mk E (repr x)
  left_inv := Quotient.ind fun _ => Quotient.sound (show E.r _ _ from rfl)
  right_inv _ := rfl

def induced (p q : Quotient E.{u}) := Below (project p) (project q)

theorem descends (p q : Admissible.{u}) :
    induced (Quotient.mk E p) (Quotient.mk E q) ↔ Red p.val q.val :=
  (reduction_iff q.property).symm

theorem strict_below : IsStrictOrder Surreal.{u} Below :=
  { irrefl := fun _ h => lt_irrefl _ h.1, trans := fun _ _ _ h k => ⟨h.1.trans k.1,h.2.trans k.2⟩ }

theorem strict_quotient : IsStrictOrder (Quotient E.{u}) induced :=
  { irrefl := fun _ h => lt_irrefl _ h.1, trans := fun _ _ _ h k => ⟨h.1.trans k.1,h.2.trans k.2⟩ }

theorem maximal (x : Surreal.{u}) : (¬ ∃ y, Below x y) ↔ ∃ a, x = ι a := by
  refine Iff.trans ?_ (maximal_iff (repr x).val)
  exact not_congr ⟨fun ⟨y,k⟩ => ⟨_,(repr y).property,(reduction_iff (repr y).property).mpr k⟩,
    fun ⟨p,h,k⟩ => ⟨p.1,(reduction_iff h).mp k⟩⟩

end Dissertation.Phase2.Reduction
