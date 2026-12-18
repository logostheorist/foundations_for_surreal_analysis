import SurrealAnalysis.RealAlgebra.OrderedRing
import SurrealAnalysis.Existential.RealClosed
import Mathlib.Tactic.Ring

/-! Pair repeated linear factors. The finite exceptional set remembers where
the resulting sum of two squares might vanish. No completeness of the order is used. -/
noncomputable section
namespace Dissertation.B055
open Polynomial Dissertation.ClusterG

variable {K : Type*} [LinearOrderedField K]

def Two (p : K[X]) : Prop := ∃ u v : K[X], p = u^2 + v^2

theorem two_square (u : K[X]) : Two (u^2) :=
  ⟨u, 0, by simp⟩

theorem Two.mul {p q : K[X]} (hp : Two p) (hq : Two q) : Two (p*q) := by
  obtain ⟨a, b, rfl⟩ := hp
  obtain ⟨c, d, rfl⟩ := hq
  exact ⟨a*c-b*d, a*d+b*c, by ring⟩

theorem Two.sos {p : K[X]} (hp : Two p) : IsSumSq p := by
  obtain ⟨a, b, rfl⟩ := hp
  rw [pow_two, pow_two]
  exact IsSumSq.sq_add _ _ (by simpa using IsSumSq.sq_add b 0 IsSumSq.zero)

/-- A factored polynomial without a root has constant sign. -/
theorem sign_without_roots {p : K[X]} (hp : Factored p)
    (h : ∀ r : K, p.eval r ≠ 0) (x y : K) : SameSign (p.eval x) (p.eval y) := by
  induction hp with
  | scalar _ => rw [eval_C, eval_C]; exact ⟨Iff.rfl, Iff.rfl⟩
  | linear _ r _ => exact (h r (by simp)).elim
  | quadratic _ a b hb ih =>
    simp only [eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    apply (ih (fun r => left_ne_zero_of_mul (by rw [← eval_mul]; exact h r))).mul
    have pos (z : K) := add_pos_of_nonneg_of_pos (sq_nonneg (z-a)) (sq_pos_of_ne_zero hb)
    exact ⟨iff_of_false (not_lt_of_ge (pos x).le) (not_lt_of_ge (pos y).le),
      iff_of_true (pos x) (pos y)⟩

/-- Even the scalar square root follows from the same factorization hypothesis. -/
theorem scalar_two (split : ∀ p : K[X], Factored p) {c : K} (hc : 0 < c) :
    Two (C c) := by
  let p : K[X] := X^2 - C c
  have ev (x : K) : p.eval x = x^2 - c := by simp [p]
  have root : ∃ r : K, p.eval r = 0 := by
    by_contra h
    have sg := sign_without_roots (split p) (fun r hr => h ⟨r,hr⟩) 0 (c+1)
    have neg : p.eval 0 < 0 := by simpa [ev] using hc
    have pos : 0 < p.eval (c+1) := by
      rw [ev, show (c+1)^2-c = c^2+(c+1) by ring]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (add_pos hc zero_lt_one)
    exact (not_lt_of_ge pos.le) (sg.1.mp neg)
  obtain ⟨r, hr⟩ := root
  rw [ev, sub_eq_zero] at hr
  rw [← hr, map_pow]
  exact two_square _

def oddPart (s : Finset K) : K[X] := ∏ r ∈ s, (X - C r)

/-- The members of s are exactly the unpaired linear factors in the given
factorization. The two-square part is strictly positive away from z. -/
theorem pair_factors {p : K[X]} (hp : Factored p) :
    ∃ (c : K) (q : K[X]) (s z : Finset K),
      p = C c * q * oddPart s ∧ Two q ∧ ∀ x ∉ z, 0 < q.eval x := by
  induction hp with
  | scalar c =>
    refine ⟨c, 1, ∅, ∅, by simp [oddPart], ⟨1,0,by simp⟩, ?_⟩
    simp
  | linear _ r ih =>
    obtain ⟨c,q,s,z,rfl,hq,hz⟩ := ih
    by_cases hr : r ∈ s
    · have rem : oddPart s = oddPart (s.erase r) * (X - C r) :=
        (Finset.prod_erase_mul s (fun a => X - C a) hr).symm
      refine ⟨c, q * (X - C r)^2, s.erase r, insert r z, ?_, hq.mul (two_square _), ?_⟩
      · rw [rem]; ring
      · intro x hx
        rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        exact mul_pos (hz x (fun h => hx (Finset.mem_insert_of_mem h)))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hx (Finset.mem_insert.mpr (.inl h)))))
    · refine ⟨c,q,insert r s,z,?_,hq,hz⟩
      unfold oddPart
      rw [Finset.prod_insert hr]
      ring
  | quadratic _ a b hb ih =>
    obtain ⟨c,q,s,z,rfl,hq,hz⟩ := ih
    refine ⟨c, q * ((X - C a)^2 + (C b)^2), s, z, ?_,
      hq.mul ⟨_,_,rfl⟩, ?_⟩
    · ring
    · intro x hx
      rw [eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_C]
      exact mul_pos (hz x hx) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb))

end Dissertation.B055
