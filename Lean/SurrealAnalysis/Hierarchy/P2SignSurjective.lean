import SurrealAnalysis.Hierarchy.P2SignHierarchy

/-! Every common fixed point occurs, including at limit indices.
Use the bounded input tree through the target birthday to find a preimage. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

open Dissertation.B025 (Extends ehrlich canonical_interval stage_small small_value Separated)
variable {F : Maps.{u}} {a : Ordinal.{u}} {x y : Surreal.{u}} {A : Sides.{u}}
variable (k : Canonical F) (h : 0 < a)
include k h

theorem Canonical.prefix (p : Extends x y) : Extends (F a x) (F a y) :=
  (ehrlich.mp (k.rule a h x)).2 _ (cut_between (fun _ => k.strict _) (k.strict a) (k.om h)
    (fun i => k.fixed _ _ (atIndex i).property _) (canonical_interval.mpr p))

theorem Canonical.lower (x : Surreal.{u}) : length x ≤ length (F a x) := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    by_contra! l
    let y := restrict x (length (F a x)) l.le
    have p : Prior y x := prior_iff_restrict.mpr ⟨_,l,rfl⟩
    have q : Prior (F a y) (F a x) := ⟨k.prefix h p.1,(k.strict a).injective.ne p.2⟩
    have b := ih y (prior_shorter p)
    exact (prior_shorter q).not_le ((length_restrict _ _).ge.trans b)

theorem Canonical.onto (fixed : ∀ b < a, F b x = x) : ∃ y, F a y = x := by
  let B : Sides.{u} :=
    ⟨{v | length v ≤ length x ∧ F a v < x},{v | length v ≤ length x ∧ x < F a v}⟩
  have sep : Separated B :=
    fun _ p _ q => (k.strict a).lt_iff_lt.mp (p.2.trans q.2)
  letI : Small.{u} B.L := stage_small _ (succ (length x)) (fun _ p => lt_succ_iff.mpr p.1)
  letI : Small.{u} B.R := stage_small _ (succ (length x)) (fun _ p => lt_succ_iff.mpr p.1)
  obtain ⟨y,p,_⟩ := small_value sep
  have eq : omegaMap x = x := by rw [← k.base]; exact fixed 0 h
  have w (v) := word_fixed (G := earlier F a) (fun i => fixed _ (atIndex i).property) v
  have m : Between (cut (earlier F a) (F a) B) x := by
    constructor
    · rintro _ ⟨v,z,l,rfl⟩
      apply lt_of_lt_of_eq _ (w v)
      apply word_strict (fun _ => k.strict _)
      rcases l with rfl|⟨u,r,rfl⟩
      · exact fixed_pos eq
      exact twice_lt (k.om h _) eq r.2
    rintro _ ⟨v,z,⟨u,r,rfl⟩,rfl⟩
    exact (w v).symm.trans_lt (word_strict (fun _ => k.strict _) v
      (lt_half eq (k.om h _) r.2))
  have low := (k.lower h y).trans ((k.presents h p).2 _ m)
  refine ⟨y,le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun g => lt_irrefl _ (p.1.2 y ⟨low,g⟩)
  exact le_of_not_gt fun g => lt_irrefl _ (p.1.1 y ⟨low,g⟩)

omit k h in
theorem range_phi (a : Ordinal.{u}) (ha : 0 < a) :
    Set.range (Phi a) = ⋂ b, ⋂ (_ : b < a), Function.fixedPoints (Phi b) := by
  ext x
  simp only [Set.mem_iInter,Function.mem_fixedPoints_iff,Set.mem_range]
  constructor
  · rintro ⟨z,rfl⟩ b l
    exact canonical_hierarchy.fixed a b l z
  exact canonical_hierarchy.onto ha

end Dissertation.Phase2.Signs.Veblen
