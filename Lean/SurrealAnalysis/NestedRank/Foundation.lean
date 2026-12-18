import SurrealAnalysis.Ranks.VeblenRank

/-! Foundation rank with a large carrier and small predecessor fibers.
The ordinal universe is independent of the universe of the carrier. -/
noncomputable section
universe u v
namespace Dissertation.GeneralRank
variable {X : Type v} {R : X → X → Prop}

/-- The least upper bound property for the successors of predecessor ranks.
This formulation also tests proposed ranks without a smallness premise. -/
def IsRank (R : X → X → Prop) (f : X → Ordinal.{u}) : Prop :=
  ∀ x a, f x ≤ a ↔ ∀ y, R y x → f y < a

theorem descends {f : X → Ordinal.{u}} (h : IsRank R f) {x y} (r : R y x) :
    f y < f x := (h x _).mp le_rfl y r

theorem rank_wf {f : X → Ordinal.{u}} (h : IsRank R f) : WellFounded R :=
  (InvImage.wf f Ordinal.lt_wf).mono (fun _ _ r => descends h r)

theorem no_self {x : X} (r : R x x) (f : X → Ordinal.{u}) : ¬ IsRank R f :=
  fun h => (descends h r).false

theorem rank_unique {f g : X → Ordinal.{u}} (h : IsRank R f) (k : IsRank R g) : f = g := by
  funext x
  induction x using (rank_wf h).induction with
  | h x ih =>
    apply le_antisymm
    · exact (h x _).mpr (fun y r => (ih y r).trans_lt (descends k r))
    · exact (k x _).mpr (fun y r => (ih y r).symm.trans_lt (descends h r))

theorem rank_zero {f : X → Ordinal.{u}} (h : IsRank R f) {x}
    (empty : ∀ y, ¬ R y x) : f x = 0 :=
  le_antisymm ((h x _).mpr (fun y r => (empty y r).elim)) (Ordinal.zero_le _)

private def rank (wf : WellFounded R) : X → Ordinal.{u} :=
  wf.fix (C := fun _ => Ordinal.{u}) (fun x rec =>
    ⨆ y : {y // R y x}, Order.succ (rec y.1 y.2))

theorem rank_eq (wf : WellFounded R) (x : X) :
    rank.{u} wf x = ⨆ y : {y // R y x}, Order.succ (rank.{u} wf y.1) := by
  unfold rank
  rw [WellFounded.fix_eq]

variable [small : ∀ x, Small.{u} {y // R y x}]

include small in
theorem rank_spec (wf : WellFounded R) : IsRank R (rank.{u} wf) := by
  intro x a
  rw [rank_eq,Ordinal.iSup_le_iff]
  exact ⟨fun h y r => Order.succ_le_iff.mp (h ⟨y,r⟩),
    fun h y => Order.succ_le_iff.mpr (h _ y.2)⟩

include small in
theorem rank_iff : (∃! f : X → Ordinal.{u}, IsRank R f) ↔ WellFounded R :=
  ⟨fun ⟨_,h,_⟩ => rank_wf h,
   fun wf => ⟨_,rank_spec.{u} wf,fun _ h => rank_unique h (rank_spec wf)⟩⟩

end Dissertation.GeneralRank
