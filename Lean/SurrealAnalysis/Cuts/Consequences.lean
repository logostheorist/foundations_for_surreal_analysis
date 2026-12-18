import SurrealAnalysis.LocalCuts.Example

/-! Edge cases and dependent statements for the proposed repair. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

open Ordinal
open Endpoints

/-- Definition 36 for the exhaustive pair itself. Varying the order
(e.g. passing to an internal stage) requires evaluating this there. -/
def OrdinaryGap (A : Sides.{u}) :=
  Separated A ∧ Exhaustive A ∧ A.L.Nonempty ∧ A.R.Nonempty ∧
  (¬ ∃ a, IsGreatest A.L a) ∧ ¬ ∃ a, IsLeast A.R a

def lowerBank (x : Surreal.{u}) : Sides.{u} := ⟨{t | t ≤ x},{t | x < t}⟩
def upperBank (x : Surreal.{u}) : Sides.{u} := ⟨{t | t < x},{t | x ≤ t}⟩

theorem rational_banks (a : Surreal.{u}) :
    let L := lowerBank a
    let R := upperBank a
    ∃ s : Separated L, ∃ t : Separated R,
      (∀ x, ¬ Between L x ∧ ¬ Between R x) ∧ N L s ≠ N R t ∧
      D L s = L ∧ D R t = R ∧ ¬ OrdinaryGap L ∧ ¬ OrdinaryGap R := by
  intro L R
  have s : Separated L := fun _ hl _ hr => (show _ ≤ a from hl).trans_lt hr
  have t : Separated R := fun _ hl _ hr => (show _ < a from hl).trans_le hr
  have e : Exhaustive L := fun x => le_or_gt x a
  have d : Exhaustive R := fun x => lt_or_ge x a
  have k : D L s = L := by rw [D,section_eval s e]; rfl
  have m : D R t = R := by rw [D,section_eval t d]; rfl
  have missed (C : Sides.{u}) (v : Exhaustive C) (x : Surreal.{u}) : ¬ Between C x :=
    fun h => (v x).elim (fun l => lt_irrefl x (h.1 x l)) (fun r => lt_irrefl x (h.2 x r))
  refine ⟨s,t,fun x => ⟨missed L e x,missed R d x⟩,?_,k,m,?_,?_⟩
  · intro eq
    have w : L = R := k.symm.trans ((congrArg reprSide eq).trans m)
    have l : a ∈ L.L := show a ≤ a from le_rfl
    rw [w] at l
    exact lt_irrefl a l
  · exact fun g => g.2.2.2.2.1 ⟨a,show a ≤ a from le_rfl,fun _ i => i⟩
  · exact fun g => g.2.2.2.2.2 ⟨a,show a ≤ a from le_rfl,fun _ i => i⟩

/-- At least one side of an unrealized separated cut fails smallness. -/
theorem boundary_large (s : Separated A) (h : IsBoundary (N A s)) :
    ¬ (Small.{u} A.L ∧ Small.{u} A.R) := by
  rintro ⟨l,r⟩
  obtain ⟨a,p,_⟩ := small_value s
  exact empty_iff.mpr ((boundary_iff s).mp h) ⟨a,p.1⟩

theorem distinct_constraints :
    ∃ A B : Sides.{u}, Presents A 0 ∧ Presents B 0 ∧ close A ≠ close B := by
  let A : Sides.{u} := ⟨∅,∅⟩
  have allB (x : Surreal.{u}) : Between A x := ⟨fun _ k => False.elim k,fun _ k => False.elim k⟩
  refine ⟨A,strict 0,⟨allB _,fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩,
    strict_value _,fun h => ?_⟩
  exact one_pos.ne (strict_between.mp (((recover (allB 0)).mp h _).mp
    (allB (toSurreal 1)))).symm

/-- An endpoint in the earlier tree is distinguished from the new point
coding its side inequalities. -/
theorem different_days (X : Surreal.{u} → Prop) (T : Ordinal.{u})
    (h : length x < T) : x ≠ S X T :=
  fun e => h.ne ((congrArg length e).trans (mark_spec T (under_lower X T)).1)

theorem interval_failure {K : Type*} [LinearOrder K] [DenselyOrdered K] {a b : K}
    (l : a < b) : IsLUB (Set.Ioo a b) b ∧ b ∉ Set.Ioo a b :=
  ⟨isLUB_Ioo l,fun h => lt_irrefl b h.2⟩

theorem square_failure {K : Type*} [LinearOrderedField K] :
    ∃ x y : K, x ∈ Set.Ioo (-2) 2 ∧ y ∈ Set.Ioo (-2) 2 ∧
      x*x ≤ 1 ∧ ¬ y*y ≤ 1 ∧ y < x := by
  refine ⟨0,-3/2,?_⟩
  simp only [Set.mem_Ioo]
  norm_num

/-- For the two-point indicator, a positive isolated point in the larger
tree has no positive witness in the smaller. -/
theorem lost_isolated {T U : Ordinal.{u}} (h : 1 < T) (e : T < U) :
    ∃ c : Surreal.{u}, BVR (flag c) = 0 ∧
      (∃! x, length x < U ∧ 0 < x ∧ level c x) ∧
      ¬ ∃ x, length x < T ∧ 0 < x ∧ level c x := by
  obtain ⟨c,pos,lt,d,_,b,_,_⟩ := local_failure h e
  have uniq (x) (l : 0 < x) (k : level c x) : x = c :=
    ((flag_level c x).mp k.2.2).resolve_left l.ne'
  refine ⟨c,b,⟨c,⟨d.trans_lt e,pos,(neg_lt_zero.mpr one_pos).trans pos,lt,
    (flag_level _ _).mpr (.inr rfl)⟩,fun x hx => uniq x hx.2.1 hx.2.2⟩,?_⟩
  rintro ⟨x,l,p,k⟩
  exact l.ne ((congrArg length (uniq x p k)).trans d)

end Dissertation.B025
