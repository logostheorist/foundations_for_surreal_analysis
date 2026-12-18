import SurrealAnalysis.Exponential.P2ExpDyadic

/-! A closer dyadic point absorbs all Taylor guards at a fixed
support position. The index bound need not have a predecessor. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm.Series
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Dissertation.CutReview Cuesta Signs.Growth Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "W" => omegaMap
variable {x y z a b w : Surreal.{u}} {s : Series.{u}} {v : Ordinal.{u}}

def frame (s : Series.{u}) (v : Ordinal.{u}) := s.cut v (fun i => s.partialSum i.val)

theorem left_grid {i : s.Ix} (l : i.val < v) {q : Dyad} (t : q.value < s.scalar i) :
    s.point i q.value ∈ (s.frame v).L := by
  refine ⟨⟨(i,q),l,t⟩,?_⟩
  change _ + q.scaled (s.scale i) = _
  rw [grid_real,s.index_value]
  rfl

theorem right_grid {i : s.Ix} (l : i.val < v) {q : Dyad} (t : s.scalar i < q.value) :
    s.point i q.value ∈ (s.frame v).R := by
  refine ⟨⟨(i,q),l,t⟩,?_⟩
  change _ + q.scaled (s.scale i) = _
  rw [grid_real,s.index_value]
  rfl

theorem prefix_bounds (i : s.Ix) (l : i.val < v) (r : ℝ) :
    (r < s.scalar i → s.point i r < s.partialSum v) ∧
    (s.scalar i < r → s.partialSum v < s.point i r) := by
  have h := (s.dyadic_recursion v).1
  constructor
  · intro k
    obtain ⟨q,u,t⟩ := dense_dyads k
    exact (s.point_strict i u).trans (h.1 _ (left_grid l t))
  intro k
  obtain ⟨q,u,t⟩ := dense_dyads k
  exact (h.2 _ (right_grid l u)).trans (s.point_strict i t)

theorem reflect_point (s : Series.{u}) (i : s.Ix) (r t : ℝ) :
    s.point i (2*t-r) = 2*s.point i t - s.point i r := by
  rw [point,point,point,map_sub,map_mul,map_ofNat]
  ring

theorem tighten (e : E x = W a) (f : E y = W b) (l : x < y)
    (d : y-x ≤ 2*(z-x)) (m : w ∈ factors (y-x)) : E x*w < E z := by
  obtain ⟨u,h,t⟩ := large_factor_compare (gap_scale e f l) d m
  have g : x < z := by linarith only [l,d]
  exact (mul_le_mul_of_nonneg_left t (exponential.1 _).le).trans_lt (step_exp g.ne _ h)

theorem tighten_right (e : E x = W a) (f : E y = W b) (l : x < y)
    (d : y-x ≤ 2*(y-z)) (m : w ∈ factors (y-x)) : E z*w < E y := by
  obtain ⟨u,h,t⟩ := large_factor_compare (gap_scale e f l) d m
  have g : z < y := by linarith only [l,d]
  exact (mul_le_mul_of_nonneg_left t (exponential.1 _).le).trans_lt (step_exp g.ne _ h)

theorem frame_left (h : x ∈ (s.frame v).L) :
    ∃ i : s.Ix, ∃ q : Dyad, i.val < v ∧ q.value < s.scalar i ∧ x = s.point i q.value := by
  obtain ⟨⟨⟨i,q⟩,l,t⟩,rfl⟩ := h
  refine ⟨i,q,l,t,?_⟩
  change _ + q.scaled (s.scale i) = _
  rw [grid_real,index_value]
  rfl

theorem frame_right (h : x ∈ (s.frame v).R) :
    ∃ i : s.Ix, ∃ q : Dyad, i.val < v ∧ s.scalar i < q.value ∧ x = s.point i q.value := by
  obtain ⟨⟨⟨i,q⟩,l,t⟩,rfl⟩ := h
  refine ⟨i,q,l,t,?_⟩
  change _ + q.scaled (s.scale i) = _
  rw [grid_real,index_value]
  rfl

variable {p : s.PureInput}

theorem left_bound (h : earlier s p v) (e : E (s.partialSum v) = W a)
    (k : x ∈ (s.frame v).L) :
    Step (E x) (W ((s.pushG p).partialSum v)) (s.partialSum v - x) ∧
    ¬ Dom (x - s.partialSum v) 1 := by
  obtain ⟨i,q,l,t,rfl⟩ := frame_left k
  have j := (prefix_bounds i l q.value).1 t
  refine ⟨?_,by simpa only [Dom,abs_sub_comm (s.point i q.value) (s.partialSum v)]
    using gap_scale (mapped_point h i l q) e j⟩
  intro w m
  obtain ⟨u,o,b⟩ := dense_dyads (show (q.value+s.scalar i)/2 < s.scalar i by linarith)
  have r := (prefix_bounds i l (2*u.value-q.value)).2 (by linarith)
  rw [reflect_point] at r
  apply (tighten (mapped_point h i l q) e j (z := s.point i u.value) (by linarith only [r]) m).trans
  rw [mapped_point h i l u]
  exact om_strict ((prefix_bounds (s := s.pushG p) i l u.value).1 b)

theorem right_bound (h : earlier s p v) (e : E (s.partialSum v) = W a)
    (k : x ∈ (s.frame v).R) :
    Step (W ((s.pushG p).partialSum v)) (E x) (x - s.partialSum v) ∧
    ¬ Dom (s.partialSum v - x) 1 := by
  obtain ⟨i,q,l,t,rfl⟩ := frame_right k
  have j := (prefix_bounds i l q.value).2 t
  refine ⟨?_,by simpa only [Dom,abs_sub_comm (s.partialSum v) (s.point i q.value)]
    using gap_scale e (mapped_point h i l q) j⟩
  intro w m
  obtain ⟨u,b,o⟩ := dense_dyads (show s.scalar i < (q.value+s.scalar i)/2 by linarith)
  have r := (prefix_bounds i l (2*u.value-q.value)).1 (by linarith)
  rw [reflect_point] at r
  apply lt_trans _ (tighten_right e (mapped_point h i l q) j (z := s.point i u.value)
    (by linarith only [r]) m)
  rw [mapped_point h i l u]
  exact mul_lt_mul_of_pos_right (om_strict
    ((prefix_bounds (s := s.pushG p) i l u.value).2 b)) m.1

end Dissertation.Phase2.NormalForm.Series
