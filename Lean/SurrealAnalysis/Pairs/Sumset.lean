import SurrealAnalysis.Pairs.NaturalProduct

/-! General sumset lemma, with one pair of ranks chosen for each element
of the image. The order on R is the order of enumeration (largest sum first
for a decreasing support). -/
noncomputable section
universe u v
namespace Dissertation.B047
open Ordinal
open scoped NaturalOps

theorem pair_wf {R : Type v} (r : R → R → Prop) [IsTrans R r] (p q : R → Ordinal.{u}) (b : Ordinal.{u}) (bound : ∀ x, q x < b)
    (step : ∀ x y, r x y → p x < p y ∨ q x < q y) : WellFounded r := by
  have aux (j : Ordinal.{u}) : ∀ x, (∀ y, r y x → ¬ Acc r y → q y < j) → Acc r x := by
    induction j using Ordinal.induction with
    | h j ih =>
      intro x l
      constructor
      intro t a
      by_contra h
      let T := {i | ∃ y, i = p y ∧ r y x ∧ ¬ Acc r y}
      obtain ⟨y,eq,bad,ne⟩ := csInf_mem (show T.Nonempty from ⟨_,t,rfl,a,h⟩)
      have sub : ∀ z, r z y → ¬ Acc r z → q z < q y := by
        intro z t nz
        exact (step _ _ t).resolve_left fun lt => lt.not_le
          (eq.ge.trans (csInf_le' (s := T) ⟨z,rfl,_root_.trans t bad,nz⟩))
      apply ne
      constructor
      intro z t
      by_contra nz
      -- Use induction in the suborder of inaccessible predecessors.
      exact nz (ih _ (l y bad ne) z (fun w s => sub w (_root_.trans s t)))
  exact ⟨fun x => aux b x (fun y _ _ => bound y)⟩

theorem image_bound {R : Type u} [LinearOrder R] (a b : Ordinal.{u})
    (p q : R → Ordinal.{u}) (hp : ∀ x, p x < a) (hq : ∀ x, q x < b)
    (step : ∀ x y, x < y → p x < p y ∨ q x < q y) :
    ∃ h : IsWellOrder R (· < ·), @Ordinal.type R (· < ·) h ≤ a ⨳ b := by
  letI : IsWellOrder R (· < ·) := {wf := pair_wf (· < ·) p q b hq step}
  refine ⟨inferInstance,?_⟩
  let c := type (α := R) (· < ·)
  by_cases ne : Nonempty R
  · have t : ∀ i, ∃ x : R, i < c → typein (· < ·) x = i := by
      intro i
      by_cases l : i < c
      · obtain ⟨x,h⟩ := typein_surj (α := R) (· < ·) l
        exact ⟨x,fun _ => h⟩
      exact ⟨Classical.choice ne,fun h => (l h).elim⟩
    choose f hf using t
    apply product_bound
    exact ⟨p ∘ f,q ∘ f,fun i _ => ⟨hp _,hq _⟩,fun i j l r =>
      step _ _ ((typein_lt_typein _).mp (by rw [hf _ (l.trans r),hf _ r];exact l))⟩
  · by_contra! h
    obtain ⟨x,_⟩ := typein_surj (α := R) (· < ·) h
    exact ne ⟨x⟩

end Dissertation.B047
