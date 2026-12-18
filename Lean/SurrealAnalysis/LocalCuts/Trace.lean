import SurrealAnalysis.Gaps.Operators
import SurrealAnalysis.Cuts.StageCuts

/-! B095/B129. The new point for a stage section codes a boundary.
It need not be the supremum in the stage or belong to the underlying set. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

variable {T U : Ordinal.{u}}
def LowerSet (P : Surreal.{u} → Prop) := ∀ a b, a < b → P b → P a

def partitionAt (T : Ordinal.{u}) (P : Surreal.{u} → Prop) : Sides.{u} :=
  ⟨{t | length t < T ∧ P t},{t | length t < T ∧ ¬ P t}⟩

theorem partition_section (T : Ordinal.{u}) {P : Surreal.{u} → Prop} (d : LowerSet P) :
    SectionAt T (partitionAt T P) := by
  constructor
  · rintro a ⟨_,ha⟩ b ⟨_,hb⟩
    exact lt_of_not_ge fun e => hb (e.eq_or_lt.elim (fun h => h.symm ▸ ha) (fun h => d b a h ha))
  · exact fun t => ⟨fun h => h.elim And.left And.left,fun h =>
      (Classical.em (P t)).imp (And.intro h) (And.intro h)⟩

def mark (T : Ordinal.{u}) {P : Surreal.{u} → Prop} (d : LowerSet P) : Surreal.{u} :=
  ((section_iff T).mp (partition_section T d)).exists.choose

theorem mark_spec (T : Ordinal.{u}) {P : Surreal.{u} → Prop} (d : LowerSet P) :
    length (mark T d) = T ∧ partitionAt T P = splitAt T (mark T d) :=
  ((section_iff T).mp (partition_section T d)).exists.choose_spec

theorem mark_test {P : Surreal.{u} → Prop} (d : LowerSet P) (h : length x < T) :
    x < mark T d ↔ P x := by
  have e : x ∈ (partitionAt T P).L ↔ x ∈ (splitAt T (mark T d)).L := by
    rw [(mark_spec T d).2]
  exact ⟨fun a => (e.mpr ⟨h,a⟩).2,fun a => (e.mp ⟨h,a⟩).2⟩

theorem mark_prefix {P Q : Surreal.{u} → Prop} (p : LowerSet P) (q : LowerSet Q)
    (e : T ≤ U) : Extends (mark T p) (mark U q) ↔ ∀ t, length t < T → (P t ↔ Q t) := by
  rw [← birthday_cone,(mark_spec T p).1,← (mark_spec T p).2]
  constructor
  · intro h t ht
    refine ⟨fun a => (mark_test q (ht.trans_le e)).mp (h.1 t ⟨ht,a⟩),fun b => ?_⟩
    exact Classical.byContradiction fun a =>
      ((mark_test q (ht.trans_le e)).mpr b).not_le (h.2 t ⟨ht,a⟩).le
  · intro h
    constructor
    · rintro t ⟨ht,a⟩
      exact (mark_test q (ht.trans_le e)).mpr ((h t ht).mp a)
    · rintro t ⟨ht,a⟩
      have ne : mark U q ≠ t := fun k =>
        (ht.trans_le e).ne ((congrArg length k.symm).trans (mark_spec U q).1)
      exact lt_of_le_of_ne (le_of_not_gt fun b =>
        a ((h t ht).mpr ((mark_test q (ht.trans_le e)).mp b))) ne

def under (X : Surreal.{u} → Prop) (T : Ordinal.{u}) (t : Surreal.{u}) :=
  ∃ x, (length x < T ∧ X x) ∧ t < x

theorem under_lower (X : Surreal.{u} → Prop) (T : Ordinal.{u}) : LowerSet (under X T) := by
  rintro a b l ⟨x,h,k⟩
  exact ⟨x,h,l.trans k⟩

def S (X : Surreal.{u} → Prop) (T : Ordinal.{u}) := mark T (under_lower X T)

theorem local_coherence (X : Surreal.{u} → Prop) (e : T < U) :
    Prior (S X T) (S X U) ↔ ∀ t, length t < T → under X U t → under X T t := by
  have ne : S X T ≠ S X U := fun h => e.ne
    (((mark_spec T (under_lower X T)).1.symm.trans (congrArg length h)).trans
      (mark_spec U (under_lower X U)).1)
  change (Extends (mark T (under_lower X T)) (mark U (under_lower X U)) ∧ _) ↔ _
  rw [and_iff_left ne,mark_prefix _ _ e.le]
  exact StageCuts.trace_exact X (fun x => length x < T) (fun x => length x < U)
    (fun _ h => h.trans e)

theorem fixed_coherence {P : Surreal.{u} → Prop} (d : LowerSet P) (e : T < U) :
    Prior (mark T d) (mark U d) :=
  ⟨(mark_prefix d d e.le).mpr (fun _ _ => Iff.rfl),
    fun h => e.ne (((mark_spec T d).1.symm.trans (congrArg length h)).trans (mark_spec U d).1)⟩

/-- A bounded example: add one new positive point born on day T to {0}.
The local supremum cuts disagree at the old point 0. -/
theorem delayed_point (a : Surreal.{u}) (ha : 0 < a) (d : length a < T) (e : T < U) :
    ∃ c : Surreal.{u}, 0 < c ∧ c < a ∧ length c = T ∧
      ¬ Prior (S (fun x => x = 0 ∨ x = c) T) (S (fun x => x = 0 ∨ x = c) U) := by
  have down : LowerSet (fun x : Surreal.{u} => x ≤ 0) := fun _ _ h b => h.le.trans b
  let c := mark T down
  have hc : length c = T := (mark_spec T down).1
  have h0 : length (0 : Surreal.{u}) < T := by
    rw [length_zero]
    exact (Ordinal.zero_le _).trans_lt d
  have pos : 0 < c := (mark_test down h0).mpr le_rfl
  have ca : c < a := lt_of_le_of_ne
    (le_of_not_gt fun l => ha.not_le ((mark_test down d).mp l))
    (fun h => d.ne ((congrArg length h.symm).trans hc))
  refine ⟨c,pos,ca,hc,fun h => ?_⟩
  obtain ⟨x,⟨hx,hx'⟩,l⟩ := (local_coherence _ e).mp h 0 h0
    ⟨c,⟨hc.trans_lt e,.inr rfl⟩,pos⟩
  rcases hx' with rfl|rfl
  · exact lt_irrefl _ l
  · exact hx.ne hc

/-- Even a moving local test eventually agrees on an entire earlier tree.
The index set of earlier points is small. -/
theorem uniform_stage (X : Surreal.{u} → Prop) (T : Ordinal.{u}) :
    ∃ B ≥ T, ∀ U ≥ B, ∀ t, length t < T → (under X U t ↔ ∃ x, X x ∧ t < x) := by
  let J := {t : Surreal.{u} | length t < T ∧ ∃ x, X x ∧ t < x}
  letI := stage_small J T (fun _ h => h.1)
  let v := (equivShrink.{u} J).symm
  choose w hw using fun i => (v i).property.2
  let B := ⨆ i, length (w i) + 1
  refine ⟨max T B,le_max_left _ _,fun U hu t ht => ⟨?_,?_⟩⟩
  · rintro ⟨x,⟨_,hx⟩,l⟩
    exact ⟨x,hx,l⟩
  · intro k
    obtain ⟨i,hi⟩ := v.surjective ⟨t,ht,k⟩
    have bound : length (w i) + 1 ≤ B := Ordinal.le_iSup (fun j => length (w j) + 1) i
    refine ⟨w i,⟨(Order.lt_succ _).trans_le (bound.trans ((le_max_right _ _).trans hu)),
      (hw i).1⟩,?_⟩
    simpa only [hi] using (hw i).2
end Dissertation.B025
