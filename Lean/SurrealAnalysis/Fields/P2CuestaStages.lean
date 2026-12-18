import SurrealAnalysis.Fields.P2CuestaOrder
import SurrealAnalysis.Cuts.BirthdayCuts

/-!
A realization of the Cuesta–Dutari iteration on the actual surreal quotient.
The successor is an order isomorphism commuting with inclusions. The previous
layer and the inserted cuts are kept apart even at principal sections.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length)
open Dissertation.B025 (SectionAt section_iff splitAt stage_small)
open Dissertation.SurdReview (Sides)
open Completion

/-- The numbers born strictly before day T. -/
def prior (T : Ordinal.{u}) : Set Surreal.{u} := {x | length x < T}

def through (T : Ordinal.{u}) : Set Surreal.{u} := prior (Order.succ T)

def newDay (T : Ordinal.{u}) : Set Surreal.{u} := through T \ prior T

variable {T U : Ordinal.{u}} {x : Surreal.{u}}

@[simp] theorem mem_prior : x ∈ prior T ↔ length x < T := Iff.rfl
@[simp] theorem mem_through : x ∈ through T ↔ length x ≤ T := by
  rw [through, mem_prior, Order.lt_succ_iff]

@[simp] theorem mem_newDay : x ∈ newDay T ↔ length x = T := by
  rw [newDay, Set.mem_diff, mem_through, mem_prior, not_lt]
  exact le_antisymm_iff.symm

theorem newDay_eq (T : Ordinal.{u}) : newDay T = {x | length x = T} :=
  Set.ext fun _ => mem_newDay

theorem through_eq (T : Ordinal.{u}) : through T = prior T ∪ newDay T := by
  ext x
  rw [Set.mem_union, mem_prior, mem_through, mem_newDay]
  exact le_iff_lt_or_eq

theorem prior_small (T : Ordinal.{u}) : Small.{u} (prior T) :=
  stage_small _ T fun _ h => h

theorem prior_zero : prior (0 : Ordinal.{u}) = ∅ :=
  Set.eq_empty_of_forall_not_mem fun _ h => (not_lt_of_ge (Ordinal.zero_le _)) (mem_prior.mp h)

theorem prior_mono (h : T ≤ U) : prior T ⊆ prior U :=
  fun _ hx => (mem_prior.mp hx).trans_le h

theorem prior_strict (h : T < U) : prior T ⊂ prior U := by
  apply (Set.ssubset_iff_of_subset (prior_mono h.le)).mpr
  exact ⟨Ordinal.toSurreal T, by simpa using h, by simp⟩

theorem prior_limit (h : T.IsLimit) : prior T = ⋃ U < T, prior U := by
  ext x
  rw [Set.mem_iUnion₂]
  exact ⟨fun hx => ⟨_, h.succ_lt (mem_prior.mp hx), mem_prior.mpr (Order.lt_succ _)⟩,
    fun ⟨_, hu, hy⟩ => prior_mono hu.le hy⟩

theorem cover_prior : (⋃ T : Ordinal.{u}, prior T) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨Order.succ (length x), mem_prior.mpr (Order.lt_succ _)⟩

theorem cover_through : (⋃ T : Ordinal.{u}, through T) = Set.univ :=
  Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨length x, mem_through.mpr le_rfl⟩

theorem partition (x : Surreal.{u}) : ∃! T : Ordinal.{u}, x ∈ newDay T :=
  ⟨length x, mem_newDay.mpr rfl, fun _ h => (mem_newDay.mp h).symm⟩

theorem least_day (x : Surreal.{u}) : IsLeast {T | x ∈ through T} (length x) :=
  ⟨mem_through.mpr le_rfl, fun _ h => mem_through.mp h⟩

/-- Forget the subtype tags on the two sides of a cut. -/
def sides {S : Set Surreal.{u}} (c : Cut S) : Sides.{u} :=
  ⟨Subtype.val '' c.L, Subtype.val '' c.R⟩

theorem is_section (c : Cut (prior T)) : SectionAt T (sides c) := by
  constructor
  · rintro _ ⟨l,hl,rfl⟩ _ ⟨r,hr,rfl⟩
    exact c.sep hl hr
  · intro x
    constructor
    · rintro (⟨y,_,rfl⟩|⟨y,_,rfl⟩) <;> exact y.property
    · intro h
      let y : prior T := ⟨x,h⟩
      exact (c.cover y).imp (fun hl => ⟨y,hl,rfl⟩) (fun hr => ⟨y,hr,rfl⟩)

theorem section_point (c : Cut (prior T)) :
    ∃! x, length x = T ∧ sides c = splitAt T x :=
  (section_iff T).mp (is_section c)

def point (c : Cut (prior T)) : Surreal.{u} := (section_point c).exists.choose

theorem point_spec (c : Cut (prior T)) :
    length (point c) = T ∧ sides c = splitAt T (point c) :=
  (section_point c).exists.choose_spec

theorem point_left {c : Cut (prior T)} {a : prior T} (h : a ∈ c.L) : a.val < point c := by
  have h' : a.val ∈ (sides c).L := ⟨a,h,rfl⟩
  rw [(point_spec c).2] at h'
  exact h'.2

theorem point_right {c : Cut (prior T)} {a : prior T} (h : a ∈ c.R) : point c < a.val := by
  have h' : a.val ∈ (sides c).R := ⟨a,h,rfl⟩
  rw [(point_spec c).2] at h'
  exact h'.2

/-- The inverse map on the new layer. -/
def trace (x : Surreal.{u}) (h : length x = T) : Cut (prior T) where
  L := {a | a.val < x}
  R := {a | x < a.val}
  cover a := lt_or_gt_of_ne (fun e =>
    (mem_prior.mp a.property).ne ((congrArg length e).trans h))
  sep := fun {a b} hl hr => (show a.val < x from hl).trans (show x < b.val from hr)

theorem point_trace (h : length x = T) : point (trace x h) = x := by
  apply (section_point (trace x h)).unique (point_spec _)
  refine ⟨h, congrArg₂ Sides.mk ?_ ?_⟩
  · ext a
    exact ⟨fun ⟨b,hb,e⟩ => e ▸ (show length b.val < T ∧ b.val < x from ⟨b.property,hb⟩),
      fun p => ⟨⟨a,p.1⟩,p.2,rfl⟩⟩
  · ext a
    exact ⟨fun ⟨b,hb,e⟩ => e ▸ (show length b.val < T ∧ x < b.val from ⟨b.property,hb⟩),
      fun p => ⟨⟨a,p.1⟩,p.2,rfl⟩⟩

def realize (T : Ordinal.{u}) : Completion (prior T) → through T
  | old a => ⟨a.val, mem_through.mpr (mem_prior.mp a.property).le⟩
  | fresh c => ⟨point c, mem_through.mpr (point_spec c).1.le⟩

theorem realize_strict (T : Ordinal.{u}) : StrictMono (realize T) := by
  intro a b h
  cases a <;> cases b
  · exact old_lt_old.mp h
  · exact point_left (old_lt_fresh.mp h)
  · exact point_right (fresh_lt_old.mp h)
  · obtain ⟨x,hx,hy⟩ := point_between h
    exact (point_right (fresh_lt_old.mp hx)).trans (point_left (old_lt_fresh.mp hy))

theorem realize_onto (T : Ordinal.{u}) : Function.Surjective (realize T) := by
  rintro ⟨x,h⟩
  rcases (mem_through.mp h).lt_or_eq with l|e
  · exact ⟨old ⟨x,l⟩,rfl⟩
  · exact ⟨fresh (trace x e),Subtype.ext (point_trace e)⟩

/-- The successor rule χ(O_T) ≃o O_(T+1). -/
def successorIso (T : Ordinal.{u}) : Completion (prior T) ≃o through T where
  toEquiv := Equiv.ofBijective (realize T) ⟨(realize_strict T).injective, realize_onto T⟩
  map_rel_iff' := (realize_strict T).le_iff_le

theorem fixes_old (x : prior T) : (successorIso T (old x)).val = x.val := rfl

theorem inserts_new (c : Cut (prior T)) :
    (successorIso T (fresh c)).val ∈ newDay T := mem_newDay.mpr (point_spec c).1

theorem day_as_cuts (T : Ordinal.{u}) :
    newDay T = Set.range (point (T := T)) := by
  ext x
  rw [mem_newDay]
  exact ⟨fun h => ⟨trace x h, point_trace h⟩, fun ⟨c,h⟩ => h ▸ (point_spec c).1⟩

theorem completion_small (T : Ordinal.{u}) : Small.{u} (Completion (prior T)) := by
  letI : Small.{u} (through T) := prior_small (Order.succ T)
  exact small_of_injective (successorIso T).injective

theorem cuts_small (T : Ordinal.{u}) : Small.{u} (Cut (prior T)) := by
  letI := completion_small T
  exact small_of_injective (f := fresh) (fun _ _ h => Completion.fresh.inj h)

end Dissertation.Phase2.Cuesta
