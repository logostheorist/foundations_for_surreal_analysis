import SurrealAnalysis.Cuts.Consequences

/-! Rational exhaustive cuts describe two different positions next to the
same number. Only the analytic projection identifies them. -/
noncomputable section
universe u
namespace Dissertation.B025
open Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length length_zero phi Preserves)
variable {A B : Sides.{u}} {x y z : Surreal.{u}}

theorem dense (l : x < y) : ∃ z, x < z ∧ z < y := by
  let C : Sides.{u} := ⟨{x},{y}⟩
  have s : Separated C := by
    intro a ha b hb
    rw [show a = x from ha,show b = y from hb]
    exact l
  letI := stage_small C.L (length x + 1) (fun a h => by rw [show a = x from h]; exact Order.lt_succ _)
  letI := stage_small C.R (length y + 1) (fun a h => by rw [show a = y from h]; exact Order.lt_succ _)
  obtain ⟨a,p,_⟩ := small_value s
  exact ⟨a,p.1.1 x rfl,p.1.2 y rfl⟩

def CutPoint (A : Sides.{u}) (a : Surreal.{u}) :=
  IsGreatest A.L a ∨ IsLeast A.R a

theorem no_jump (s : Separated A) (e : Exhaustive A)
    (l : IsGreatest A.L x) (r : IsLeast A.R y) : False := by
  obtain ⟨z,a,b⟩ := dense (s x l.1 y r.1)
  exact (e z).elim (fun h => a.not_le (l.2 h)) (fun h => b.not_le (r.2 h))

theorem unique_endpoint (s : Separated A) (e : Exhaustive A)
    (p : CutPoint A x) (q : CutPoint A y) : x = y := by
  rcases p with l|r <;> rcases q with a|b
  · exact (a.2 l.1).antisymm (l.2 a.1)
  · exact (no_jump s e l b).elim
  · exact (no_jump s e a r).elim
  · exact (r.2 b.1).antisymm (b.2 r.1)

open Classical in
def analytic : Result.{u} → Result.{u}
  | .num a => .num a
  | .boundary C s e =>
    if h : ∃ a, CutPoint C a then .num h.choose else .boundary C s e

theorem collapse (s : Separated A) (e : Exhaustive A) (p : CutPoint A x) :
    analytic (.boundary A s e) = .num x := by
  have h : ∃ a, CutPoint A a := ⟨_,p⟩
  rw [analytic,dif_pos h]
  exact congrArg Result.num (unique_endpoint s e h.choose_spec p)

theorem analytic_idem (r : Result.{u}) : analytic (analytic r) = analytic r := by
  cases r with
  | num _ => rfl
  | boundary C s e =>
    by_cases h : ∃ a, CutPoint C a
    · rw [collapse s e h.choose_spec]
      rfl
    · have eq : analytic (.boundary C s e) = .boundary C s e := by rw [analytic,dif_neg h]
      rw [eq,eq]

def analyticSides (A : Sides.{u}) (s : Separated A) := reprSide (analytic (N A s))

theorem analytic_read (s : Separated A) :
    N (analyticSides A s) (repr_sep (analytic (N A s))) = analytic (N A s) := read_back _

theorem analytic_criterion (s : Separated A) : IsBoundary (analytic (N A s)) ↔
    Exhaustive (close A) ∧ ¬ ∃ a, CutPoint (close A) a := by
  by_cases h : Exhaustive (close A)
  · rw [boundary_eq s h,analytic]
    split
    next p => exact ⟨fun f => False.elim f,fun k => (k.2 p).elim⟩
    next p => exact ⟨fun _ => ⟨h,p⟩,fun _ => trivial⟩
  · obtain ⟨x,p,_⟩ := exists_value (Classical.byContradiction fun n => h (empty_iff.mp n))
    rw [(num_iff s).mpr p]
    exact ⟨fun f => False.elim f,fun k => (h k.1).elim⟩

theorem analytic_gap (s : Separated A) :
    OrdinaryGap (close A) ↔ IsBoundary (analytic (N A s)) ∧
      (close A).L.Nonempty ∧ (close A).R.Nonempty := by
  rw [analytic_criterion]
  constructor
  · rintro ⟨_,e,l,r,a,b⟩
    exact ⟨⟨e,fun ⟨x,p⟩ => p.elim (fun i => a ⟨x,i⟩) (fun i => b ⟨x,i⟩)⟩,l,r⟩
  · rintro ⟨⟨e,k⟩,l,r⟩
    exact ⟨close_sep s,e,l,r,fun ⟨x,p⟩ => k ⟨x,.inl p⟩,fun ⟨x,p⟩ => k ⟨x,.inr p⟩⟩

theorem agree_iff (s : Separated A) :
    N A s = analytic (N A s) ↔ ¬ (Exhaustive (close A) ∧ ∃ a, CutPoint (close A) a) := by
  constructor
  · rintro eq ⟨h,p⟩
    have b := (boundary_iff s).mpr h
    rw [eq] at b
    exact ((analytic_criterion s).mp b).2 p
  · intro k
    by_cases h : Exhaustive (close A)
    · have p : ¬ ∃ a, CutPoint (close A) a := fun p => k ⟨h,p⟩
      rw [boundary_eq s h,analytic,dif_neg p]
    · obtain ⟨x,p,_⟩ := exists_value (Classical.byContradiction fun n => h (empty_iff.mp n))
      rw [(num_iff s).mpr p]
      rfl

theorem banks_collapse (a : Surreal.{u}) :
    ∃ s : Separated (lowerBank a), ∃ t : Separated (upperBank a),
      N (lowerBank a) s ≠ N (upperBank a) t ∧
      analytic (N (lowerBank a) s) = .num a ∧ analytic (N (upperBank a) t) = .num a := by
  obtain ⟨s,t,_,ne,_⟩ := rational_banks a
  have e : Exhaustive (lowerBank a) := fun y => le_or_gt y a
  have d : Exhaustive (upperBank a) := fun y => lt_or_ge y a
  refine ⟨s,t,ne,?_,?_⟩
  · rw [section_eval s e]
    exact collapse s e (.inl ⟨show a ≤ a from le_rfl,fun _ i => i⟩)
  · rw [section_eval t d]
    exact collapse t d (.inr ⟨show a ≤ a from le_rfl,fun _ i => i⟩)

theorem analytic_side_test (s : Separated A) :
    close A = analyticSides A s ↔
    (∀ x y, Between A x → Between A y → x = y) ∧
    ¬ (Exhaustive (close A) ∧ ∃ a, CutPoint (close A) a) := by
  rw [← old_test s,← agree_iff s]
  constructor
  · intro h
    have e : N A s = analytic (N A s) := by
      refine (N_closed s).symm.trans ((N_congr _ (repr_sep (analytic (N A s))) ?_).trans
        (analytic_read s))
      exact congrArg close h
    exact ⟨h.trans (congrArg reprSide e.symm),e⟩
  · exact fun h => h.1.trans (congrArg reprSide h.2)

end Dissertation.B025
