import SurrealAnalysis.Fields.P2CuestaIteration
import SurrealAnalysis.Trees.P2Order
import SurrealAnalysis.Trees.P2SignTree
import SurrealAnalysis.Majorants.Equality
import SurrealAnalysis.Cuts.Closure

/-!
The canonical pair contains all proper predecessors, split according to the
ordinary order. Its uniqueness concerns this pair, whereas numerical equality
of presentations needs only betweenness and directional domination.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length length_zero length_ordinal le_length)
open Dissertation.B025 Dissertation.SurdReview
open Dissertation.Phase2.Signs
open Ordinal (toSurreal)
variable {A : Sides.{u}} {x y : Surreal.{u}}

theorem newDay_level (T : Ordinal.{u}) : newDay T = signTree.level T := newDay_eq T

theorem canonical_full (x : Surreal.{u}) :
    (canonical x).L ∪ (canonical x).R = {y | Prior y x} := by
  ext y
  exact ⟨fun p => p.elim And.left And.left,
    fun h => (lt_or_gt_of_ne h.2).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)⟩

theorem canonical_unique (x : Surreal.{u}) :
    ∃! A : Sides.{u}, A.L ∪ A.R = {y | Prior y x} ∧ Between A x := by
  refine ⟨canonical x,⟨canonical_full x,(canonical_presents x).1⟩,?_⟩
  rintro A ⟨e,b⟩
  have m (t) : t ∈ A.L ∨ t ∈ A.R ↔ Prior t x := by
    rw [← Set.mem_union,e]
    rfl
  apply sides_ext
  · exact fun t => ⟨fun h => ⟨(m t).mp (.inl h),b.1 _ h⟩,
      fun a => ((m t).mpr a.1).resolve_right (fun h => a.2.not_le (b.2 _ h).le)⟩
  · exact fun t => ⟨fun h => ⟨(m t).mp (.inr h),b.2 _ h⟩,
      fun a => ((m t).mpr a.1).resolve_left (fun h => a.2.not_le (b.1 _ h).le)⟩

theorem canonical_timely (x : Surreal.{u}) : Timely (canonical x) x :=
  ⟨fun _ h => prior_shorter h.1,fun _ h => prior_shorter h.1⟩

theorem timely_iff (A : Sides.{u}) (x : Surreal.{u}) :
    Timely A x ↔ A.L ∪ A.R ⊆ prior (length x) :=
  ⟨fun h t ht => ht.elim (h.1 t) (h.2 t),
   fun h => ⟨fun _ ht => h (.inl ht), fun _ ht => h (.inr ht)⟩⟩

theorem canonical_sets (x : Surreal.{u}) :
    Small.{u} (canonical x).L ∧ Small.{u} (canonical x).R :=
  ⟨Dissertation.B025.stage_small _ _ (canonical_timely x).1,
    Dissertation.B025.stage_small _ _ (canonical_timely x).2⟩

theorem canonical_cofinality (x : Surreal.{u}) :
    Presents (canonical x) x ∧ ∀ B, Presents B x → Dominates B (canonical x) :=
  ⟨canonical_presents _,fun _ p => inverse_domination p⟩

theorem first_positive : Presents (⟨{0},∅⟩ : Sides.{u}) 1 := by
  refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
  · rintro _ rfl
    exact zero_lt_one
  · intro y h
    rw [← emb_unit,length_ordinal]
    by_contra! l
    exact (h.1 _ rfl).ne' (length_eq_zero_iff.mp (Ordinal.lt_one_iff_zero.mp l))

theorem positive_day_one (h : 0 < y) (e : length y ≤ length 1) : y = 1 := by
  have p : Between (⟨{0},∅⟩ : Sides.{u}) y :=
    ⟨fun t ht => (show t = 0 from ht).symm ▸ h,fun _ ht => False.elim ht⟩
  exact unique_value ⟨p,fun z hz => e.trans (first_positive.2 z hz)⟩ first_positive

/-- A presentation can use only proper predecessors and satisfy the domination
test while omitting some predecessors. This explains the role of "all". -/
theorem fewer_options :
    ∃ x : Surreal.{u}, ∃ A : Sides.{u}, Presents A x ∧ A ≠ canonical x ∧
      (∀ t ∈ A.L ∪ A.R, Prior t x) ∧ ∀ B, Presents B x → Dominates B A := by
  let x : Surreal.{u} := toSurreal 2
  have h : 1 < x := by
    rw [← emb_unit]
    exact toSurreal.strictMono one_lt_two
  have p : Prior 1 x := ⟨simplest first_positive
    ⟨fun t ht => (show t = 0 from ht).symm ▸ (zero_lt_one.trans h),
      fun _ ht => False.elim ht⟩,h.ne⟩
  let A : Sides.{u} := ⟨{1},∅⟩
  refine ⟨x,A,⟨⟨?_,fun _ hr => False.elim hr⟩,?_⟩,?_,?_,?_⟩
  · rintro _ rfl
    exact h
  · intro z hz
    have pos : 1 < z := hz.1 _ rfl
    rw [← emb_unit] at pos
    rw [show length x = 2 from length_ordinal _,← Ordinal.succ_one]
    exact Order.succ_le_iff.mpr (toSurreal.lt_iff_lt.mp (pos.trans_le (le_length z)))
  · intro e
    have h0 := zero_lt_one.trans h
    have m : 0 ∈ (canonical x).L := ⟨⟨zero_prefix _,h0.ne⟩,h0⟩
    rw [← e] at m
    exact zero_ne_one m
  · rintro t (ht|ht)
    · exact (show t = 1 from ht).symm ▸ p
    · exact False.elim ht
  · intro B b
    refine ⟨?_,fun _ hr => False.elim hr⟩
    rintro _ rfl
    exact (inverse_domination b).1 1 ⟨p,h⟩

theorem strict_simplicity (s : Separated A) [Small.{u} A.L] [Small.{u} A.R] :
    {z | Between A z}.Nonempty ∧ Set.OrdConnected {z | Between A z} ∧
      ∃! x, Between A x ∧ ∀ y, Between A y → y ≠ x → length x < length y := by
  obtain ⟨hn,hc,x,⟨b,p⟩, _⟩ := Dissertation.Phase2.Order.cut_realization s
  refine ⟨hn,hc,x,⟨b,fun y h n => prior_shorter ⟨p y h,n.symm⟩⟩,?_⟩
  rintro y ⟨hy,q⟩
  exact Classical.byContradiction fun h => (q x b (Ne.symm h)).not_le (p y hy).1

theorem realization_cone (p : Presents A x) :
    {x} ⊆ {y | Between A y} ∧ {y | Between A y} ⊆ {y | Extends x y} ∧
    {y | Extends x y} = {y | Between (canonical x) y} ∧
    (Timely A x → {y | Between A y} = {y | Extends x y}) :=
  ⟨Set.singleton_subset_iff.mpr p.1,fun _ h => simplest p h,
   Set.ext (fun _ => canonical_interval.symm),fun t => Set.ext (fun _ => timely p t)⟩

theorem zero_presentations :
    let A : Sides.{u} := ⟨∅,∅⟩
    let B : Sides.{u} := ⟨{-1},{1}⟩
    Presents A 0 ∧ Presents B 0 ∧ Timely A 0 ∧ ¬ Timely B 0 ∧
      {y | Between A y} = Set.univ ∧ {y | Between B y} = Set.Ioo (-1) 1 := by
  intro A B
  have ha (y) : Between A y := ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩
  have hb (y) : Between B y ↔ -1 < y ∧ y < 1 := by simp [Between,B]
  have hm (y : Surreal.{u}) : length 0 ≤ length y := by simp
  exact ⟨⟨ha _,fun _ _ => hm _⟩,⟨(hb 0).mpr ⟨neg_lt_zero.mpr zero_lt_one,zero_lt_one⟩,
    fun _ _ => hm _⟩,⟨fun _ h => False.elim h,fun _ h => False.elim h⟩,
    fun t => (t.2 1 rfl).not_le (hm _),Set.eq_univ_of_forall ha, Set.ext hb⟩

end Dissertation.Phase2.Cuesta
