import SurrealAnalysis.Passing.Passage

/-! The omega-map case of Bagayoko and van der Hoeven, Surreal substructures,
Proposition 5.2 and Example 5.3. A coherent infinite chain of preimages
suffices. The separator argument is on the actual surreal quotient. -/

noncomputable section
universe u
namespace Dissertation.Passing.Iteration
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.SurdReview
open Dissertation.B060 (length)

variable {x y z : Surreal.{u}}

theorem omega_strict : StrictMono (omegaMap : Surreal.{u} → Surreal.{u}) :=
  fun _ _ lt => cmp (om_pos _) (om_index _) (om_index _) lt

private theorem left_prefix (m : Minimal x y z) : (word z).Prefix (word x) :=
  min_prefix (.inr ⟨m.1,le_rfl,fun t l r => m.2.2 t l (r.trans m.2.1)⟩)

private theorem unique_min {w : Surreal.{u}} (m : Minimal x y z) (n : Minimal x y w) :
    z = w :=
  prefix_unique (left_prefix m) (left_prefix n)
    ((m.2.2 _ n.1 n.2.1).antisymm (n.2.2 _ m.1 m.2.1))

/-- Minimality between monomials descends to their exponents. -/
private theorem minimal_power {e f d : Scale.{u}} (m : Minimal e.val f.val d.val) :
    Minimal (power e) (power f) (power d) := by
  refine ⟨power_le.mpr m.1,power_le.mpr m.2.1,?_⟩
  intro t l r
  obtain ⟨s,ms⟩ := separator (power_le.mpr (m.1.trans m.2.1))
  obtain ⟨g,rfl⟩ := onto s
  refine le_trans ?_ (ms.2.2 t l r)
  apply le_of_not_gt
  intro lt
  have pref := left_prefix ms
  have pd := lift_prefix (left_prefix m)
  have p : (word (power g)).Prefix (word (power d)) :=
    ⟨lt.le,fun i hi => (pref.2 i hi).trans (pd.2 i (hi.trans lt)).symm⟩
  exact (shorter_scale lt p).not_le
    (m.2.2 _ (power_le.mp ms.1) (power_le.mp ms.2.1))

def middle (x y : Surreal.{u}) :=
  (separator (min_le_max : min x y ≤ max x y)).choose

private theorem middle_spec (x y : Surreal.{u}) :
    Minimal (min x y) (max x y) (middle x y) :=
  (separator (min_le_max : min x y ≤ max x y)).choose_spec

private theorem increasing_spec (h : x ≤ y) : Minimal x y (middle x y) := by
  simpa only [min_eq_left h,max_eq_right h] using middle_spec x y

private theorem middle_comm (x y : Surreal.{u}) : middle x y = middle y x := by
  apply unique_min (middle_spec x y)
  simpa only [min_comm y x,max_comm y x] using middle_spec y x

private theorem ordered_middle (h : x ≤ y) :
    middle (omegaMap x) (omegaMap y) = omegaMap (middle x y) := by
  obtain ⟨e,rfl⟩ := onto x
  obtain ⟨f,rfl⟩ := onto y
  obtain ⟨d,m⟩ := Scale.interval_scale (power_le.mp h)
  rw [scale_value,scale_value,unique_min (increasing_spec h) (minimal_power m),scale_value]
  exact unique_min (increasing_spec (power_le.mp h)) m

theorem omega_middle (x y : Surreal.{u}) :
    middle (omegaMap x) (omegaMap y) = omegaMap (middle x y) := by
  rcases le_total x y with h | h
  · exact ordered_middle h
  · rw [middle_comm, ordered_middle h, middle_comm]

private theorem drop_of_lt (h : x < y) (e : length x = length y) :
    length (middle x y) < length x := by
  obtain ⟨t,l,r,b⟩ := earlier_between h e
  exact ((increasing_spec h.le).2.2 t l.le r.le).trans_lt b

private theorem drop (h : x ≠ y) (e : length x = length y) :
    length (middle x y) < length x := by
  rcases lt_or_gt_of_ne h with l | l
  · exact drop_of_lt l e
  · rw [middle_comm]
    exact (drop_of_lt l e.symm).trans_eq e.symm

private theorem distinct_middles (h : x ≠ y) (e : length x = length y)
    (a : x = omegaMap y) (b : y = omegaMap z) : middle x y ≠ middle y z := by
  intro c
  have short := (drop h e).trans_eq e
  have neq : middle x y ≠ y := fun eq => short.ne (congrArg length eq)
  rcases lt_or_gt_of_ne h with l | l
  · have r := omega_strict.lt_iff_lt.mp (a.symm.trans_lt (l.trans_eq b))
    exact neq (le_antisymm (increasing_spec l.le).2.1
      ((increasing_spec r.le).1.trans_eq c.symm))
  · have r := omega_strict.lt_iff_lt.mp (b.symm.trans_lt (l.trans_eq a))
    rw [middle_comm x y,middle_comm y z] at c
    rw [middle_comm x y] at neq
    exact neq (le_antisymm (c.le.trans (increasing_spec r.le).2.1)
      (increasing_spec l.le).1)

/-- A shortest nonstationary start would have an even shorter one
between it and its next preimage. -/
theorem fixed_tail (X : ℕ → Surreal.{u}) (h : ∀ n, X n = omegaMap (X (n+1))) :
    omegaMap (X 0) = X 0 := by
  by_contra ne
  let bad := {t : Ordinal.{u} | ∃ Y : ℕ → Surreal.{u}, length (Y 0) = t ∧
    Y 0 ≠ Y 1 ∧ ∀ n, Y n = omegaMap (Y (n+1))}
  have inhabited : bad.Nonempty :=
    ⟨_,X,rfl,fun e => ne ((congrArg omegaMap e).trans (h 0).symm),h⟩
  obtain ⟨Y,len,neq,stepY⟩ := csInf_mem inhabited
  have eq : length (Y 0) = length (Y 1) := by
    refine le_antisymm (len.trans_le (csInf_le' (s := bad) ?_)) ?_
    · refine ⟨fun i => Y (i+1),rfl,?_,fun i => stepY (i+1)⟩
      intro e
      exact neq ((stepY 0).trans ((congrArg omegaMap e).trans (stepY 1).symm))
    · exact (omega_lower (Y 1)).trans_eq (congrArg length (stepY 0).symm)
  apply (drop neq eq).not_le
  refine len.trans_le (csInf_le' (s := bad) ⟨fun i => middle (Y i) (Y (i+1)),rfl,
    distinct_middles neq eq (stepY 0) (stepY 1),?_⟩)
  intro n
  exact (congrArg₂ middle (stepY n) (stepY (n+1))).trans (omega_middle _ _)

end Dissertation.Passing.Iteration

#print axioms Dissertation.Passing.Iteration.omega_middle
#print axioms Dissertation.Passing.Iteration.fixed_tail
