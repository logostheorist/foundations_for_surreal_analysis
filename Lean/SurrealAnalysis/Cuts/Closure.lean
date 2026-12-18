import SurrealAnalysis.Cuts.BirthdayCuts

/-! Parentheses retain both independently indexed sides. Equality of the two
sets of named inequalities is literal equality of Sides. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

theorem sides_ext (l : ∀ t, t ∈ A.L ↔ t ∈ B.L) (r : ∀ t, t ∈ A.R ↔ t ∈ B.R) :
    A = B := congrArg₂ Sides.mk (Set.ext l) (Set.ext r)

def close (A : Sides.{u}) : Sides.{u} :=
  ⟨{t | ∃ l ∈ A.L, t ≤ l}, {t | ∃ r ∈ A.R, r ≤ t}⟩

theorem close_sep (s : Separated A) : Separated (close A) := by
  rintro _ ⟨l,hl,d⟩ _ ⟨r,hr,e⟩
  exact (d.trans_lt (s _ hl _ hr)).trans_le e

theorem close_between : Between (close A) x ↔ Between A x := by
  constructor
  · exact fun h => ⟨fun t ht => h.1 t ⟨t,ht,le_rfl⟩,fun t ht => h.2 t ⟨t,ht,le_rfl⟩⟩
  · intro h
    constructor
    · rintro t ⟨l,hl,d⟩
      exact d.trans_lt (h.1 l hl)
    · rintro t ⟨r,hr,d⟩
      exact (h.2 r hr).trans_le d

theorem close_value : Presents (close A) x ↔ Presents A x := by
  simp only [Presents,close_between]

theorem close_dom : (close A).L ⊆ (close B).L ∧ (close A).R ⊆ (close B).R ↔
    Dominates B A := by
  constructor
  · exact fun h => ⟨fun t ht => h.1 ⟨t,ht,le_rfl⟩,fun t ht => h.2 ⟨t,ht,le_rfl⟩⟩
  · intro h
    constructor
    · rintro t ⟨l,hl,e⟩
      obtain ⟨b,hb,d⟩ := h.1 l hl
      exact ⟨b,hb,e.trans d⟩
    · rintro t ⟨r,hr,e⟩
      obtain ⟨b,hb,d⟩ := h.2 r hr
      exact ⟨b,hb,d.trans e⟩

theorem close_eq : close A = close B ↔ Dominates B A ∧ Dominates A B := by
  rw [← close_dom,← close_dom]
  constructor
  · intro e
    rw [e]
    exact ⟨⟨Set.Subset.rfl,Set.Subset.rfl⟩,Set.Subset.rfl,Set.Subset.rfl⟩
  · rintro ⟨⟨l,r⟩,⟨s,t⟩⟩
    exact congrArg₂ Sides.mk (Set.Subset.antisymm l s) (Set.Subset.antisymm r t)

theorem close_idem (A : Sides.{u}) : close (close A) = close A := by
  apply close_eq.mpr
  exact ⟨⟨fun _ h => h, fun _ h => h⟩,
    fun t ht => ⟨t,⟨t,ht,le_rfl⟩,le_rfl⟩,fun t ht => ⟨t,⟨t,ht,le_rfl⟩,le_rfl⟩⟩

theorem outside : ¬ Between A x ↔ x ∈ (close A).L ∨ x ∈ (close A).R := by
  constructor
  · intro h
    by_contra e
    exact h ⟨fun l hl => lt_of_not_ge (fun d => e (.inl ⟨l,hl,d⟩)),
      fun r hr => lt_of_not_ge (fun d => e (.inr ⟨r,hr,d⟩))⟩
  · rintro (⟨l,hl,d⟩|⟨r,hr,d⟩) h
    · exact (h.1 _ hl).not_le d
    · exact (h.2 _ hr).not_le d

theorem recover_left (h : Between A x) :
    y ∈ (close A).L ↔ y < x ∧ ¬ Between A y := by
  refine ⟨fun l => ⟨(close_between.mpr h).1 _ l,outside.mpr (.inl l)⟩,fun e => ?_⟩
  exact (outside.mp e.2).resolve_right fun r => e.1.not_le ((close_between.mpr h).2 _ r).le

theorem recover_right (h : Between A x) :
    y ∈ (close A).R ↔ x < y ∧ ¬ Between A y := by
  refine ⟨fun r => ⟨(close_between.mpr h).2 _ r,outside.mpr (.inr r)⟩,fun e => ?_⟩
  exact (outside.mp e.2).resolve_left fun l => e.1.not_le ((close_between.mpr h).1 _ l).le

theorem recover (h : Between A x) : close A = close B ↔ ∀ t, Between A t ↔ Between B t := by
  constructor
  · intro e t
    rw [← close_between, e,close_between]
  · intro eq
    have k := (eq x).mp h
    exact sides_ext (fun t => by rw [recover_left h,recover_left k,eq t])
      (fun t => by rw [recover_right h,recover_right k,eq t])

theorem timely_eq (p : Presents A x) (q : Presents B y) (a : Timely A x) (b : Timely B y) :
    x = y ↔ close A = close B := by
  constructor
  · rintro rfl
    exact (recover p.1).mpr fun _ => (timely p a).trans (timely q b).symm
  · intro e
    have h := close_value.mpr p
    rw [e] at h
    exact unique_value h (close_value.mpr q)

def strict (x : Surreal.{u}) : Sides.{u} := ⟨{t | t < x},{t | x < t}⟩

theorem strict_between : Between (strict x) y ↔ y = x := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt fun l => lt_irrefl y (h.2 y l))
      (le_of_not_gt fun l => lt_irrefl y (h.1 y l))
  · rintro rfl
    exact ⟨fun _ h => h,fun _ h => h⟩

theorem strict_value (x : Surreal.{u}) : Presents (strict x) x :=
  ⟨strict_between.mpr rfl,fun _ h => (congrArg length (strict_between.mp h).symm).le⟩

theorem strict_eq (h : Between A x) :
    close A = strict x ↔ ∀ t, Between A t → t = x := by
  constructor
  · intro e t b
    apply strict_between.mp
    rw [← e,close_between]
    exact b
  · intro s
    apply sides_ext
    · intro t
      rw [recover_left h]
      exact ⟨And.left,fun l => ⟨l,fun b => (show t < x from l).ne (s t b)⟩⟩
    · intro t
      rw [recover_right h]
      exact ⟨And.left,fun l => ⟨l,fun b => (show x < t from l).ne (s t b).symm⟩⟩
end Dissertation.B025
