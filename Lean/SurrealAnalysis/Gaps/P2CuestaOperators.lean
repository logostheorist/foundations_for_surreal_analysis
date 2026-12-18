import SurrealAnalysis.Cuts.P2CuestaFilling
import SurrealAnalysis.Gaps.Analytic

/-! §2.4.2. Predicate presentations, stage refinement and the two evaluation
operators. B025.D denotes the representative pair. Its evaluation is the
dissertation's Dedekind value, defined here as dedekind. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B060 (length length_zero length_neg length_ordinal)
open Dissertation.B025 Dissertation.SurdReview
variable {A B : Sides.{u}} {x y : Surreal.{u}}

theorem refinement (a : Surreal.{u}) :
    SectionAt (length a) (splitAt (length a) a) ∧
    (∀ T ≥ length a, Presents (splitAt T a) a) ∧
    realizations (splitAt (length a) a) = {y | Extends a y} ∧
    Antitone (fun T => realizations (splitAt T a)) ∧
    (⋂ T ≥ length a, realizations (splitAt T a)) = {a} := by
  refine ⟨?_,fun _ h => split_value h,Set.ext (fun _ => birthday_cone),?_,?_⟩
  · have e := (point_spec (trace a rfl)).2
    rw [point_trace] at e
    rw [← e]
    exact is_section _
  · exact fun _ _ h _ p =>
      ⟨fun l hl => p.1 l ⟨hl.1.trans_le h,hl.2⟩,fun r hr => p.2 r ⟨hr.1.trans_le h,hr.2⟩⟩
  · ext y
    rw [Set.mem_iInter₂]
    exact contraction

theorem strict_dominates (p : Presents A x) : Dominates (strict x) A :=
  ⟨fun l h => ⟨l,p.1.1 l h,le_rfl⟩,fun r h => ⟨r,p.1.2 r h,le_rfl⟩⟩

theorem close_mono (l : A.L ⊆ B.L) (r : A.R ⊆ B.R) :
    (close A).L ⊆ (close B).L ∧ (close A).R ⊆ (close B).R :=
  close_dom.mpr ⟨fun t h => ⟨t,l h,le_rfl⟩,fun t h => ⟨t,r h,le_rfl⟩⟩

theorem complement (A : Sides.{u}) :
    realizations A = ((close A).L ∪ (close A).R)ᶜ := by
  ext x
  rw [Set.mem_compl_iff, Set.mem_union, ← outside, not_not]
  rfl

theorem shrink (l : A.L ⊆ B.L) (r : A.R ⊆ B.R) : realizations B ⊆ realizations A :=
  fun _ h => ⟨fun _ hl => h.1 _ (l hl),fun _ hr => h.2 _ (r hr)⟩

def collected (C : Ordinal.{u} → Sides.{u}) : Sides.{u} :=
  ⟨⋃ i, (C i).L, ⋃ i, (C i).R⟩

theorem intersection (C : Ordinal.{u} → Sides.{u}) :
    realizations (collected C) = ⋂ i, realizations (C i) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · exact fun p i =>
      ⟨fun _ l => p.1 _ (Set.mem_iUnion.mpr ⟨i,l⟩),fun _ r => p.2 _ (Set.mem_iUnion.mpr ⟨i,r⟩)⟩
  · intro h
    constructor
    · intro l hl
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hl
      exact (h i).1 l hi
    · intro r hr
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hr
      exact (h i).2 r hi

theorem cut_sequence (C : Ordinal.{u} → Sides.{u})
    (sm : ∀ i, Small.{u} (C i).L ∧ Small.{u} (C i).R)
    (cross : ∀ i j, ∀ a ∈ (C i).L, ∀ b ∈ (C j).R, a < b)
    (inc : ∀ i j, i ≤ j → (C i).L ⊆ (C j).L ∧ (C i).R ⊆ (C j).R) :
    Separated (collected C) ∧
    (∃ f : Ordinal.{u} → Surreal.{u}, (∀ i, Presents (C i) (f i)) ∧ ∀ i j, i ≤ j → Extends (f i) (f j)) ∧
    ((⋂ i, realizations (C i)) = ∅ ↔ Exhaustive (close (collected C))) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
    exact cross i j a hi b hj
  · have each (i) : ∃! t, Presents (C i) t := by
      obtain ⟨l,r⟩ := sm i
      exact small_value (cross i i)
    let f i := (each i).exists.choose
    have p (i) : Presents (C i) (f i) := (each i).exists.choose_spec
    exact ⟨f,p, fun i j h => simplest (p i)
      (shrink (inc i j h).1 (inc i j h).2 (p j).1)⟩
  · rw [← intersection, empty_test, Set.eq_univ_iff_forall]
    rfl

def dedekind (A : Sides.{u}) (s : Separated A) : Result.{u} :=
  N (D A s) (repr_sep (N A s))

theorem dedekind_eq (s : Separated A) : dedekind A s = N A s := ND s

theorem invariance (s : Separated A) (t : Separated B)
    (h : (Dominates B A ∧ Dominates A B) ∨ ∃ x, Presents A x ∧ Presents B x) :
    N A s = N B t ∧ dedekind A s = dedekind B t := by
  rw [dedekind_eq,dedekind_eq,and_self]
  rcases h with d|⟨_,p,q⟩
  · exact N_congr s t (close_eq.mpr d)
  · exact (numeric_congr s t p q).1

theorem section_and_side_tests (s : Separated A) :
    (IsBoundary (N A s) ↔ Exhaustive (close A)) ∧
    (close A = reprSide (N A s) ↔ (realizations A).Subsingleton) :=
  ⟨boundary_iff s,(old_test s).trans ⟨fun h _ hx _ hy => h _ _ hx hy,
    fun h _ _ hx hy => h hx hy⟩⟩

theorem analytic_agreement (s : Separated A) :
    analytic (dedekind A s) = N A s ↔ ¬ (Exhaustive (close A) ∧ ∃ a, CutPoint (close A) a) := by
  rw [dedekind_eq,eq_comm,agree_iff]

theorem representative_large (v : Result.{u}) :
    ¬ (Small.{u} (reprSide v).L ∧ Small.{u} (reprSide v).R) := by
  intro sm
  cases v with
  | num x =>
    let f : Ordinal.{u} → (strict x).R := fun i =>
      ⟨x + (Ordinal.toSurreal i + 2),
        lt_add_of_pos_right _ (zero_lt_one.trans (denominator i))⟩
    letI : Small.{u} (strict x).R := sm.2
    exact not_injective_of_ordinal_of_small f fun i j h =>
      Ordinal.toSurreal.injective (add_right_cancel (add_left_cancel (congrArg Subtype.val h)))
  | boundary a s e =>
    apply boundary_large s _ sm
    rw [section_eval s e]
    exact trivial

theorem extended_image (v : Result.{u}) :
    ∃ A : Sides.{u}, ∃ s : Separated A, ¬ (Small.{u} A.L ∧ Small.{u} A.R) ∧ N A s = v :=
  ⟨reprSide v,repr_sep v,representative_large v,read_back v⟩

end Dissertation.Phase2.Cuesta
