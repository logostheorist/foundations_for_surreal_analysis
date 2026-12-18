import SurrealAnalysis.RealAlgebra.Pairs

/-! Nonnegativity excludes a negative scalar and any unpaired linear factors. -/
namespace Dissertation.B055
open Polynomial Dissertation.ClusterG

variable {K : Type*} [LinearOrderedField K]

theorem right_sign (s : Finset K) {x : K} (h : ∀ r ∈ s, r < x) :
    0 < (oddPart s).eval x := by
  induction s using Finset.induction_on with
  | empty => simp [oddPart]
  | @insert a s ha ih =>
    have e : oddPart (insert a s) = (X - C a) * oddPart s :=
      Finset.prod_insert ha
    rw [e, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr (h a (Finset.mem_insert_self _ _)))
      (ih (fun r hr => h r (Finset.mem_insert_of_mem hr)))

/-- Just left of the largest unpaired root, all other unpaired factors are
positive. Avoid every exceptional zero, including repeated roots. -/
theorem negative_point (s z : Finset K) (hs : s.Nonempty) :
    ∃ x ∉ z, (oddPart s).eval x < 0 := by
  obtain ⟨r,hr,hm⟩ := s.exists_max_image id hs
  let L := s.erase r ∪ z.filter (fun a => a < r)
  have sep : ∀ a ∈ L, ∀ b ∈ ({r} : Finset K), a < b := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp hb]
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨hne,ha'⟩ := Finset.mem_erase.mp h
      exact lt_of_le_of_ne (hm _ ha') hne
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨x,hl,hx⟩ := finite_gap field_mid zero_lt_one _ _ sep
  have xr := hx r (Finset.mem_singleton_self _)
  have outside : x ∉ z := fun h => lt_irrefl x (hl x
    (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨h,xr⟩))))
  have rem : oddPart s = oddPart (s.erase r) * (X - C r) :=
    (Finset.prod_erase_mul s (fun a => X - C a) hr).symm
  refine ⟨x, outside, ?_⟩
  rw [rem, eval_mul, eval_sub, eval_X, eval_C]
  exact mul_neg_of_pos_of_neg (right_sign _ (fun a ha => hl a (Finset.mem_union.mpr (.inl ha))))
    (sub_lt_zero.mpr xr)

/-- Only the factorization of univariate polynomials over the coefficient
field is imported as a real-algebraic hypothesis. -/
theorem two_of_nonneg (split : ∀ p : K[X], Factored p) (p : K[X])
    (h : ∀ x : K, 0 ≤ p.eval x) : Two p := by
  obtain ⟨c,q,s,z,rfl,hq,hz⟩ := pair_factors (split p)
  simp only [eval_mul, eval_C] at h
  rcases lt_trichotomy c 0 with hc | hc | hc
  · obtain ⟨x,hl,_⟩ := finite_gap field_mid (zero_lt_one (α := K)) (s ∪ z) ∅
      (by simp)
    have hx : x ∉ z := fun h' => lt_irrefl x (hl x (Finset.mem_union.mpr (.inr h')))
    have hs := right_sign s (fun a ha => hl a (Finset.mem_union.mpr (.inl ha)))
    exact (not_lt_of_ge (h x) (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hc (hz x hx)) hs)).elim
  · exact ⟨0,0,by simp [hc]⟩
  · by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hneg⟩ := negative_point s z hs
      exact (not_lt_of_ge (h x) (mul_neg_of_pos_of_neg (mul_pos hc (hz x hx)) hneg)).elim
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, show oddPart (∅ : Finset K) = 1 by
        simp [oddPart], mul_one]
      exact (scalar_two split hc).mul hq

theorem nonneg_iff_two (split : ∀ p : K[X], Factored p) (p : K[X]) :
    (∀ x : K, 0 ≤ p.eval x) ↔ ∃ u v : K[X], p = u^2 + v^2 :=
  ⟨two_of_nonneg split p, fun h => eval_nonneg (Two.sos h)⟩

theorem nonneg_iff_sos (split : ∀ p : K[X], Factored p) (p : K[X]) :
    (∀ x : K, 0 ≤ p.eval x) ↔ IsSumSq p :=
  ⟨fun h => (two_of_nonneg split p h).sos, eval_nonneg⟩

end Dissertation.B055
