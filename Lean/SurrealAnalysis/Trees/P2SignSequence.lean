import SurrealAnalysis.Cuts.Simplicity

/-! Background, Definitions 1–3. Ordinal sign sequences, their realization on
the Conway quotient, and the predecessor order. The domain of a sequence is
exactly its proper indices. B045's padded words are auxiliary data only. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B025 (Extends)
open Dissertation.B060 (length length_zero)
open Dissertation.SurdReview (Prior prior_shorter)
open Ordinal

structure Sequence where
  domain : Ordinal.{u}
  sign : Set.Iio domain → Bool

def Sequence.pad (s : Sequence.{u}) : Word.{u} :=
  ⟨s.domain, fun i => if h : i < s.domain then s.sign ⟨i,h⟩ else false⟩

def signs (x : Surreal.{u}) : Sequence.{u} :=
  ⟨length x, fun i => (word x).plus i.val⟩

@[simp] theorem signs_domain (x : Surreal.{u}) : (signs x).domain = length x := rfl

private theorem signs_sym (x : Surreal.{u}) (i : Ordinal.{u}) :
    (signs x).pad.sym i = (word x).sym i := by
  have e : (word x).len = length x := rfl
  by_cases h : i < length x <;> simp only [Word.sym, Sequence.pad, signs, e, h, if_true,
    if_false, dif_pos, dif_neg, not_false_eq_true]

theorem signs_injective : Function.Injective signs.{u} := by
  have excl (x y : Surreal.{u}) (h : signs x = signs y) (lt : x < y) : False := by
    obtain ⟨i,_,hi⟩ := ordered lt
    rw [← signs_sym, ← signs_sym, h] at hi
    exact (lt_irrefl _ hi)
  intro x y h
  exact le_antisymm (le_of_not_gt (excl y x h.symm)) (le_of_not_gt (excl x y h))

theorem signs_surjective : Function.Surjective signs.{u} := by
  rintro ⟨d, f⟩
  obtain ⟨x, hx, h⟩ := realise_prefix (Sequence.pad ⟨d,f⟩) d le_rfl
  subst d
  refine ⟨x, congrArg (Sequence.mk (length x)) (funext fun i => ?_)⟩
  have e := h i i.property
  change (word x).plus i = f i
  unfold Word.sym at e
  have hi : (i : Ordinal) < (word x).len := i.property
  have hj : (i : Ordinal) < length x := i.property
  simp only [if_pos hi, Sequence.pad, if_pos hj, dif_pos hj] at e
  cases a : (word x).plus i <;> cases b : f i <;> simp [a,b] at e ⊢

def sequenceEquiv : Surreal.{u} ≃ Sequence.{u} :=
  Equiv.ofBijective signs ⟨signs_injective, signs_surjective⟩

def realize (s : Sequence.{u}) : Surreal.{u} := sequenceEquiv.symm s

@[simp] theorem signs_realize (s : Sequence.{u}) : signs (realize s) = s :=
  sequenceEquiv.apply_symm_apply s

@[simp] theorem realize_signs (x : Surreal.{u}) : realize (signs x) = x :=
  sequenceEquiv.symm_apply_apply x

@[simp] theorem length_realize (s : Sequence.{u}) : length (realize s) = s.domain :=
  congrArg Sequence.domain (signs_realize s)

theorem realize_sign (s : Sequence.{u}) (i : Ordinal.{u}) (hi : i < s.domain) :
    (word (realize s)).plus i = s.sign ⟨i,hi⟩ := by
  have h := congrArg (fun a : Sequence => a.pad.plus i) (signs_realize s)
  change (signs (realize s)).pad.plus i = s.pad.plus i at h
  simpa only [Sequence.pad, signs, dif_pos hi, dif_pos (hi.trans_eq (length_realize s).symm)] using h

instance : LinearOrder Sequence.{u} := LinearOrder.lift' realize sequenceEquiv.symm.injective

def sequenceOrderIso : Surreal.{u} ≃o Sequence.{u} where
  toEquiv := sequenceEquiv
  map_rel_iff' := by
    intro x y
    change realize (signs x) ≤ realize (signs y) ↔ x ≤ y
    simp

/-- The induced order compares at the first different symbol. The values
of the three symbols in `Word.sym` are 0 for minus, 1 for end, 2 for plus. -/
theorem lex_iff (s t : Sequence.{u}) : s < t ↔
    ∃ i, (∀ j < i, s.pad.sym j = t.pad.sym j) ∧ s.pad.sym i < t.pad.sym i := by
  obtain ⟨x,rfl⟩ := signs_surjective s
  obtain ⟨y,rfl⟩ := signs_surjective t
  change realize (signs x) < realize (signs y) ↔ _
  simp only [realize_signs, signs_sym]
  exact Address.compare.symm

variable {x y z : Surreal.{u}}

theorem extends_refl (x : Surreal.{u}) : Extends x x := ⟨le_rfl, fun _ _ => rfl⟩

theorem extends_trans (a : Extends x y) (b : Extends y z) : Extends x z :=
  ⟨a.1.trans b.1, fun i hi => (a.2 i hi).trans (b.2 i (hi.trans_le a.1))⟩

theorem extends_antisymm (a : Extends x y) (b : Extends y x) : x = y :=
  prefix_unique a (extends_refl y) (a.1.antisymm b.1)

theorem prior_iff : Prior x y ↔ Extends x y ∧ length x < length y :=
  ⟨fun h => ⟨h.1, prior_shorter h⟩, fun h => ⟨h.1, fun e => h.2.ne (congrArg length e)⟩⟩

theorem shorter_of_common (a : Extends x z) (b : Extends y z) (h : length x ≤ length y) :
    Extends x y :=
  ⟨h, fun i hi => (a.2 i hi).trans (b.2 i (hi.trans_le h)).symm⟩

theorem zero_prefix (x : Surreal.{u}) : Extends 0 x := by
  refine ⟨show length 0 ≤ length x by simp, ?_⟩
  intro i hi
  exact (not_lt_of_ge (show length (0 : Surreal.{u}) ≤ i by simp) hi).elim

theorem length_eq_zero_iff : length x = 0 ↔ x = 0 :=
  ⟨fun h => prefix_unique (extends_refl x) (zero_prefix x) (h.trans length_zero.symm),
   fun e => e.symm ▸ length_zero⟩

/-- Restriction to the ordinal initial segment below `i`. -/
def restrict (y : Surreal.{u}) (i : Ordinal.{u}) (_h : i ≤ length y) : Surreal.{u} :=
  realize ⟨i, fun j => (word y).plus j.val⟩

@[simp] theorem length_restrict (i : Ordinal.{u}) (h : i ≤ length y) :
    length (restrict y i h) = i := length_realize _

theorem restrict_prefix (i : Ordinal.{u}) (h : i ≤ length y) :
    Extends (restrict y i h) y := by
  refine ⟨(length_restrict i h).trans_le h, ?_⟩
  intro j hj
  exact realize_sign ⟨i, fun k => (word y).plus k.val⟩ j (hj.trans_eq (length_restrict i h))

theorem prior_iff_restrict :
    Prior x y ↔ ∃ (i : Ordinal.{u}) (h : i < length y), restrict y i h.le = x := by
  constructor
  · intro p
    have hi := prior_shorter p
    exact ⟨_, hi, prefix_unique (restrict_prefix _ hi.le) p.1 (length_restrict _ hi.le)⟩
  · rintro ⟨i,h,rfl⟩
    exact prior_iff.mpr ⟨restrict_prefix i h.le,(length_restrict i h.le).trans_lt h⟩

abbrev Predecessors (y : Surreal.{u}) := {x // Prior x y}

def predOrder (y : Surreal.{u}) (a b : Predecessors y) : Prop := Prior a.val b.val

/-- On the predecessors, birthday is a strict order isomorphism with the
ordinal interval. The inherited *numerical* order on the subtype is not used. -/
def predecessorIso (y : Surreal.{u}) :
    predOrder y ≃r (fun a b : Set.Iio (length y) => a < b) where
  toFun a := ⟨length a.val, prior_shorter a.property⟩
  invFun i := ⟨restrict y i.val i.property.le, prior_iff_restrict.mpr ⟨_, i.property, rfl⟩⟩
  left_inv a := Subtype.ext (prefix_unique (restrict_prefix _ (prior_shorter a.property).le)
    a.property.1 (length_restrict _ (prior_shorter a.property).le))
  right_inv i := Subtype.ext (length_restrict _ i.property.le)
  map_rel_iff' := by
    intro a b
    change length a.val < length b.val ↔ Prior a.val b.val
    exact ⟨fun h => prior_iff.mpr ⟨shorter_of_common a.property.1 b.property.1
      (le_of_lt h),h⟩, fun h => prior_shorter h⟩

instance predWellOrder (y : Surreal.{u}) : IsWellOrder _ (predOrder y) :=
  ((predecessorIso y).trans (enumIsoToType (length y)).toRelIsoLT).toRelEmbedding.isWellOrder

theorem predecessor_rank (y : Surreal.{u}) :
    type (predOrder y) = lift.{u+1} (length y) := by
  have h := ((predecessorIso y).trans (enumIsoToType (length y)).toRelIsoLT).ordinal_lift_type_eq
  rwa [type_toType, lift_id'.{u,u+1}] at h

theorem predecessor_small (y : Surreal.{u}) : Small.{u} (Predecessors y) :=
  small_of_injective (predecessorIso y).injective

end Dissertation.Phase2.Signs
