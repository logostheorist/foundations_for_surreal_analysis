import SurrealAnalysis.RealAlgebra.Univariate
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Corollary 3. Use the algebraic-closure characterization cited in
the proof. A nonreal root forces the real quadratic factor because a
linear remainder vanishing there has both coefficients zero. -/
noncomputable section
namespace Dissertation.B055
open Polynomial Dissertation.ClusterG
variable {K E : Type*} [LinearOrderedField K] [Field E]

structure Complexification (j : K →+* E) where
  i : E
  square : i^2 = -1
  coordinates : ∀ z, ∃ a b, z = j a + j b * i

private theorem quadratic_dvd (j : K →+* E) {z : E} {p : K[X]}
    (outside : z ∉ Set.range j) (root : p.eval₂ j z = 0)
    (q : K[X]) (mon : q.Monic) (deg : q.natDegree = 2) (van : q.eval₂ j z = 0) :
    q ∣ p := by
  have ne : q ≠ 1 := by rintro rfl; simp at deg
  have lt := natDegree_modByMonic_lt p mon ne
  rw [deg] at lt
  obtain ⟨a,b,e⟩ := exists_eq_X_add_C_of_natDegree_le_one (show (p %ₘ q).natDegree ≤ 1 by omega)
  have w := congrArg (fun t : K[X] => t.eval₂ j z) (modByMonic_add_div p mon)
  simp only [e,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,van,root,zero_mul,add_zero] at w
  have ha : a = 0 := by
    by_contra h
    apply outside
    refine ⟨-b/a,?_⟩
    rw [map_div₀,map_neg,div_eq_iff ((map_ne_zero j).mpr h),mul_comm]
    exact (eq_neg_of_add_eq_zero_left w).symm
  subst a
  simp at w
  rw [← modByMonic_eq_zero_iff_dvd mon,e,w]
  simp

theorem Complexification.factors {j : K →+* E} (c : Complexification j) [IsAlgClosed E]
    (p : K[X]) : Factored p := by
  induction p using (measure (fun f : K[X] => f.natDegree)).wf.induction with
  | h p ih =>
    by_cases d : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero d]
      exact .scalar _
    have nz : p ≠ 0 := by rintro rfl; simp at d
    have pos := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero d)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (p.map j)
      (by rw [degree_map_eq_of_injective j.injective]; exact pos.ne')
    rw [IsRoot,eval_map] at hz
    have smaller (q r : K[X]) (eq : p = q*r) (hr : 0 < r.natDegree) : Factored q := by
      apply ih
      change q.natDegree < p.natDegree
      rw [eq] at nz ⊢
      rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
      exact Nat.lt_add_of_pos_right hr
    by_cases k : z ∈ Set.range j
    · obtain ⟨a,rfl⟩ := k
      rw [eval₂_at_apply,_root_.map_eq_zero] at hz
      obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from hz)
      rw [mul_comm] at e
      exact e.symm ▸ Factored.linear (smaller q _ e (by simp)) a
    obtain ⟨a,b,e⟩ := c.coordinates z
    have hb : b ≠ 0 := by
      rintro rfl
      exact k ⟨a,by simpa using e.symm⟩
    let r : K[X] := (X-C a)^2 + (C b)^2
    have deg : r.natDegree = 2 := by
      unfold r
      rw [← map_pow,natDegree_add_C,(monic_X_sub_C a).natDegree_pow,natDegree_X_sub_C,mul_one]
    have mon : r.Monic := by
      apply ((monic_X_sub_C a).pow 2).add_of_left
      rw [← map_pow]
      apply lt_of_le_of_lt degree_C_le
      rw [← natDegree_pos_iff_degree_pos,(monic_X_sub_C a).natDegree_pow,natDegree_X_sub_C]
      decide
    have van : r.eval₂ j z = 0 := by
      simp only [r,eval₂_add,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C,e,add_sub_cancel_left,
        mul_pow,c.square]
      ring
    obtain ⟨q,f⟩ := quadratic_dvd j k hz r mon deg van
    rw [mul_comm] at f
    exact f.symm ▸ Factored.quadratic (smaller q r f (by rw [deg]; decide)) a b hb

theorem Complexification.two_squares {j : K →+* E} (c : Complexification j) [IsAlgClosed E]
    (p : K[X]) :
    ((∀ x : K, 0 ≤ p.eval x) ↔ IsSumSq p) ∧ (IsSumSq p ↔ ∃ u v : K[X], p = u^2 + v^2) :=
  ⟨nonneg_iff_sos c.factors p,(nonneg_iff_sos c.factors p).symm.trans (nonneg_iff_two c.factors p)⟩

end Dissertation.B055
