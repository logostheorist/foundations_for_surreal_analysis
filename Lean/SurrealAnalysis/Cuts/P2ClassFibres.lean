import SurrealAnalysis.Cuts.P2ClassValues
import SurrealAnalysis.Reduction.P2ReductionClass

/-! Realization predicates over one value, and the two projections in Theorem 29.
The raw cut data in a lift are forgotten before identifying coefficients. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Projections
open Dissertation.B060 (length)
open Dissertation.B025 Dissertation.SurdReview Cuesta Reduction
open Compounds.Syntax (presentations)
variable {x y : Surreal.{u}}

theorem many_inputs (x : Surreal.{u}) : ¬ Small.{u} {c : Presentation // value c = x} := by
  intro s
  apply Compounds.Syntax.many_presentations x
  let f (a : presentations x) : Presentation := ⟨a.val,x,a.property.2.2.1⟩
  have p (a : presentations x) : value (f a) = x := unique_value (spec _) a.property.2.2
  apply small_of_injective (f := fun a => (⟨f a,p a⟩ : {c : Presentation // value c = x}))
  exact fun _ _ e => Subtype.ext (congrArg (fun c => c.val.val) e)

theorem fixed_image (x : Surreal.{u}) :
    value '' {c | value c = x} = {x} := by
  ext z
  exact ⟨by rintro ⟨c,h,rfl⟩; exact h,by rintro rfl; exact ⟨standard _,standard_value _,standard_value _⟩⟩

theorem zero_pairs (x : Surreal.{u}) : repeatPair x 0 = x := by
  by_contra ne
  have h := prior_shorter (show Prior x (repeatPair x 0) from ⟨repeat_prefix _ _,Ne.symm ne⟩)
  simp [repeat_length] at h

def cap (x : Surreal.{u}) (i : Ordinal.{u}) : Sides.{u} :=
  ⟨(canonical x).L,insert (repeatPair x (Order.succ i)) (canonical x).R⟩

theorem cap_spec (x : Surreal.{u}) (i : Ordinal.{u}) : cap x i ∈ presentations x := by
  obtain ⟨l,r⟩ := canonical_sets x
  have p := canonical_presents x
  refine ⟨l,?_,⟨p.1.1,?_⟩,fun y h => p.2 y ⟨h.1,fun _ m => h.2 _ (.inr m)⟩⟩
  · change Small.{u} (insert _ (canonical x).R : Set Surreal)
    infer_instance
  rintro _ (rfl|m)
  · exact (zero_pairs x).symm.trans_lt (repeat_mono x
      ((Ordinal.zero_le i).trans_lt (Order.lt_succ i)))
  exact p.1.2 _ m

def capped (x : Surreal.{u}) (i : Ordinal.{u}) : Presentation :=
  ⟨cap x i,x,(cap_spec x i).2.2.1⟩

theorem capped_value (x : Surreal.{u}) (i : Ordinal.{u}) : value (capped x i) = x :=
  unique_value (spec _) (cap_spec x i).2.2

theorem cap_strict (x : Surreal.{u}) : StrictMono (fun i => realizations (cap x i)) := by
  intro i j e
  have h := repeat_mono x (Order.succ_lt_succ e)
  constructor
  · intro y m
    refine ⟨m.1,?_⟩
    rintro _ (rfl|k)
    · exact (m.2 _ (.inl rfl)).trans h
    exact m.2 _ (.inr k)
  intro sub
  have a := canonical_interval.mpr (repeat_prefix x (Order.succ i))
  have b : repeatPair x (Order.succ i) ∈ realizations (cap x j) := by
    refine ⟨a.1,?_⟩
    rintro _ (rfl|k)
    · exact h
    exact a.2 _ k
  exact lt_irrefl _ ((sub b).2 _ (.inl rfl))

theorem many_intervals (x : Surreal.{u}) :
    ¬ Small.{u} {c : Quotient agreement // readValue c = x} := by
  intro s
  let f (i : Ordinal.{u}) : {c : Quotient agreement // readValue c = x} :=
    ⟨Quotient.mk agreement (capped x i),capped_value x i⟩
  apply not_injective_of_ordinal_of_small f
  intro i j e
  exact (cap_strict x).injective (Quotient.exact (congrArg Subtype.val e))

/-- Keep the presentation of the exponent together with the admissible value pair. -/
abbrev Lifted := {p : Presentation.{u} × Admissible.{u} // value p.1 = p.2.val.1}

def pairs (p : Lifted.{u}) : Admissible.{u} := p.val.2

def liftedE : Setoid Lifted.{u} := Setoid.ker (fun p => value p.val.1)

theorem factors (p q : Lifted.{u}) : liftedE.r p q ↔ E.r (pairs p) (pairs q) := by
  change value p.val.1 = value q.val.1 ↔ p.val.2.val.1 = q.val.2.val.1
  rw [p.property,q.property]

def liftPair (q : Admissible.{u}) : Lifted.{u} :=
  ⟨⟨standard q.val.1,q⟩,standard_value _⟩

theorem lifted_large (q : Lifted.{u}) : ¬ Small.{u} {p // liftedE.r p q} := by
  intro sm
  apply many_inputs q.val.2.val.1
  let f (c : {c // value c = q.val.2.val.1}) : {p // liftedE.r p q} :=
    ⟨⟨⟨c.val,q.val.2⟩,c.property⟩,c.property.trans q.property.symm⟩
  apply small_of_injective (f := f)
  exact fun _ _ e => Subtype.ext (congrArg (fun a => a.val.val.1) e)

theorem pairs_image (q : Lifted.{u}) :
    pairs '' {p | liftedE.r p q} = {p | E.r p (pairs q)} := by
  ext p
  constructor
  · rintro ⟨a,m,rfl⟩
    exact (factors a q).mp m
  intro h
  exact ⟨liftPair p,(factors _ _).mpr h,rfl⟩

theorem pairs_small (q : Lifted.{u}) : Small.{u} (pairs '' {p | liftedE.r p q}) := by
  rw [pairs_image]
  exact fibre_small (pairs q)

def collapse : Quotient liftedE.{u} ≃ Quotient E.{u} where
  toFun := Quotient.map pairs (fun p q => (factors p q).mp)
  invFun := Quotient.map liftPair (fun p q => (factors (liftPair p) (liftPair q)).mpr)
  left_inv := Quotient.ind fun p => Quotient.sound ((factors (liftPair (pairs p)) p).mpr (E.refl (pairs p)))
  right_inv := Quotient.ind fun _ => rfl

theorem quotient_value (p : Lifted.{u}) :
    project (collapse (Quotient.mk _ p)) = value p.val.1 := p.property.symm

end Dissertation.Phase2.Projections
