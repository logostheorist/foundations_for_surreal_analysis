import SurrealAnalysis.Trees.P2SignTree

/-! Fullness, the two orders, and separated small cuts. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs
open Dissertation.B045.Address
open Dissertation.B025 (Extends Separated small_value canonical_interval)
open Dissertation.B060 (length)
open Dissertation.SurdReview (Prior prior_shorter Sides)
open Ordinal

section Chains
variable {β : Ordinal.{u}} (f : Set.Iio β → Surreal.{u})

/-- The least birthday strictly larger than every birthday along the chain. -/
def nextHeight : Ordinal.{u} := ⨆ i, Order.succ (length (f i))

theorem shorter_next (i : Set.Iio β) : length (f i) < nextHeight f :=
  Order.succ_le_iff.mp (Ordinal.le_iSup (fun j => Order.succ (length (f j))) i)

theorem next_eq_inf :
    nextHeight f = sInf {γ | ∀ i, length (f i) < γ} :=
  le_antisymm
    (le_csInf ⟨_,shorter_next f⟩ (fun _ h => Ordinal.iSup_le fun i => Order.succ_le_iff.mpr (h i)))
    (csInf_le' (shorter_next f))

open scoped Classical in
/-- Read the union of the signs, padding a possible last new index with
minus. For a limit chain no padding occurs. -/
def unionSigns : Sequence.{u} :=
  ⟨nextHeight f, fun j => decide (∃ i, j.val < length (f i) ∧ (word (f i)).plus j.val = true)⟩

def unionPoint := realize (unionSigns f)

@[simp] theorem length_union : length (unionPoint f) = nextHeight f := length_realize _

variable {f}

theorem union_prefix (hf : signTree.Chain f) (i : Set.Iio β) : Extends (f i) (unionPoint f) := by
  refine ⟨(shorter_next f i).le.trans_eq (length_union f).symm, ?_⟩
  intro j hj
  have l : j < length (f i) := hj
  have e := realize_sign (unionSigns f) j (l.trans (shorter_next f i))
  rw [unionPoint, e, Bool.eq_iff_iff]
  simp only [unionSigns, decide_eq_true_eq]
  constructor
  · exact fun p => ⟨i,l,p⟩
  · rintro ⟨k,hk,h⟩
    rcases lt_trichotomy i k with a|rfl|a
    · exact ((hf a).1.2 _ l).trans h
    · exact h
    · exact ((hf a).1.2 _ hk).symm.trans h

theorem union_immediate (hf : signTree.Chain f) :
    signTree.ChainImmediate f (unionPoint f) :=
  ⟨fun i => prior_iff.mpr ⟨union_prefix hf i, (shorter_next f i).trans_eq (length_union f).symm⟩,
    (length_union f).trans (next_eq_inf f)⟩

/-- A chain with no greatest index has just one immediate successor.
The empty chain is included. -/
theorem union_unique (hf : signTree.Chain f) (hb : β = 0 ∨ Order.IsSuccLimit β)
    {y : Surreal.{u}} (hy : signTree.ChainImmediate f y) : y = unionPoint f := by
  have e : length y = nextHeight f := hy.2.trans (next_eq_inf f).symm
  have eq := e.trans (length_union f).symm
  refine prefix_unique ⟨eq.le,?_⟩ (extends_refl _) eq
  intro j hj
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup.mp (show j < nextHeight f from hj.trans_eq e)
  have l : i.val < β := i.property
  have lt : Order.succ i.val < β := by
    rcases hb with h|h
    · exact False.elim ((not_lt_of_ge (show β ≤ i.val by simp [h])) l)
    · exact h.succ_lt l
  let k : Set.Iio β := ⟨_, lt⟩
  have step : i < k := Order.lt_succ i.val
  have jl : j < length (f k) := hi.trans_le (Order.succ_le_iff.mpr (prior_shorter (hf step)))
  exact ((hy.1 k).1.2 _ jl).symm.trans ((union_prefix hf k).2 _ jl)

theorem full : signTree.{u}.Full :=
  ⟨fun x => ⟨_,_,exactly_two x⟩,fun _ _ _ h => ⟨_,union_immediate h⟩⟩

end Chains

section Lexicographic
variable {x y z : Surreal.{u}}

private theorem common_ancestor (lt : x < y) (inc : signTree.Incomparable x y) :
    ∃ z, Prior z x ∧ Prior z y ∧ x < z ∧ z < y := by
  obtain ⟨z,h⟩ := separator lt.le
  have px : Extends z x :=
    min_prefix (.inr ⟨h.1,le_rfl,fun t a b => h.2.2 t a (b.trans h.2.1)⟩)
  have py : Extends z y :=
    min_prefix (.inl ⟨le_rfl,h.2.1,fun t a b => h.2.2 t (h.1.trans a) b⟩)
  have l : z ≠ x := by
    rintro rfl
    exact inc.2.1 ⟨py,lt.ne⟩
  have r : z ≠ y := by
    rintro rfl
    exact inc.2.2 ⟨px,lt.ne.symm⟩
  exact ⟨z,⟨px,l⟩,⟨py,r⟩,h.1.lt_of_ne l.symm,h.2.1.lt_of_ne r⟩

private theorem separates (a : Prior z x) (b : Prior z y) (l : x < z) (r : z < y) :
    signTree.Incomparable x y := by
  refine ⟨(l.trans r).ne,fun p => ?_,fun p => ?_⟩
  · exact r.not_le ((canonical_interval.mpr p.1).2 z ⟨a,l⟩).le
  · exact l.not_le ((canonical_interval.mpr p.1).1 z ⟨b,r⟩).le

private theorem swap (h : signTree.Incomparable x y) : signTree.Incomparable y x :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem lexicographic : signTree.{u}.Lexicographic := by
  intro a b
  constructor
  · intro h
    rcases lt_or_gt_of_ne h.1 with l|l
    · obtain ⟨c,x,y,z⟩ := common_ancestor l h
      exact ⟨c,x,y,.inl z⟩
    · obtain ⟨c,x,y,z⟩ := common_ancestor l (swap h)
      exact ⟨c,y,x,.inr z⟩
  · rintro ⟨c,x,y,⟨l,r⟩|⟨l,r⟩⟩
    · exact separates x y l r
    · exact swap (separates y x l r)

/-- Completeness for small separated sides, including both empty sides.
It makes no assertion that a proper-Class gap has a surreal value. -/
theorem complete : signTree.{u}.Complete := by
  refine ⟨lexicographic,?_⟩
  intro L R hl hr h
  obtain ⟨y,p,_⟩ := small_value (A := (⟨L,R⟩ : Sides.{u})) h
  exact ⟨y,p.1⟩

end Lexicographic
end Dissertation.Phase2.Signs
