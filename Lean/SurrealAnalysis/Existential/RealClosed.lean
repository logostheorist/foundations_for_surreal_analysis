import SurrealAnalysis.Existential.Cells
import Mathlib.Algebra.Polynomial.Eval

/-! B089. Work over the ordered-field factorization characterization of real closedness. -/
namespace Dissertation.ClusterG
open Polynomial
variable {A B : Type*} [LinearOrderedField A] [LinearOrderedField B]

/-- Arbitrary scalar (including zero), linear factors with repetition and
strictly positive quadratics. This is the external algebraic input for A. -/
inductive Factored : A[X] → Prop where
  | scalar (c : A) : Factored (C c)
  | linear {p : A[X]} (h : Factored p) (r : A) : Factored (p * (X - C r))
  | quadratic {p : A[X]} (h : Factored p) (a b : A) (hb : b ≠ 0) :
      Factored (p * ((X - C a)^2 + (C b)^2))

def SameSign (u v : B) := (u < 0 ↔ v < 0) ∧ (0 < u ↔ 0 < v)

theorem SameSign.mul {x y u v : B} (h : SameSign x y) (k : SameSign u v) :
    SameSign (x * u) (y * v) := by
  simp only [SameSign, mul_neg_iff, mul_pos_iff, h.1, h.2, k.1, k.2, and_self]

theorem quad_pos (i : A →+* B) (x : B) (a b : A) (hb : b ≠ 0) :
    0 < (x - i a)^2 + (i b)^2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ((map_ne_zero i).mpr hb))

theorem root_in_image (i : A →+* B) {p : A[X]} (hp : Factored p)
    (hn : p ≠ 0) {x : B} (hx : p.eval₂ i x = 0) : ∃ a, i a = x := by
  induction hp with
  | scalar c =>
    rw [eval₂_C] at hx
    exact (hn (by rw [(map_eq_zero i).mp hx, map_zero])).elim
  | linear _ r ih =>
    rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, mul_eq_zero] at hx
    rcases hx with h' | h'
    · exact ih (left_ne_zero_of_mul hn) h'
    · exact ⟨r, (sub_eq_zero.mp h').symm⟩
  | quadratic _ a b hb ih =>
    rw [eval₂_mul, eval₂_add, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C,
      eval₂_pow, eval₂_C, mul_eq_zero] at hx
    exact ih (left_ne_zero_of_mul hn) (hx.resolve_right (quad_pos i x a b hb).ne')

theorem sign_cells (i : A →+* B) {p : A[X]} (hp : Factored p) :
    ∃ s : Finset A, ∀ x y, Region i s x y → SameSign (p.eval₂ i x) (p.eval₂ i y) := by
  induction hp with
  | scalar c =>
    refine ⟨∅, fun x y _ => ?_⟩
    rw [eval₂_C, eval₂_C]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | linear _ r ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨insert r s, fun x y hxy => ?_⟩
    simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    apply (hs x y (fun a ha => hxy a (Finset.mem_insert_of_mem ha))).mul
    obtain ⟨l, u⟩ := hxy r (Finset.mem_insert_self _ _)
    simp only [SameSign, sub_lt_zero, sub_pos, l, u, iff_self, and_self]
  | quadratic _ a b hb ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun x y hxy => ?_⟩
    simp only [eval₂_mul, eval₂_add, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C]
    apply (hs x y hxy).mul
    have hx := quad_pos i x a b hb
    have hy := quad_pos i y a b hb
    exact ⟨iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge hy.le), iff_of_true hx hy⟩

theorem field_atoms (i : A →+* B) (split : ∀ p : A[X], Factored p) (p q : A[X]) :
    Controlled i (fun x => p.eval₂ i x < q.eval₂ i x) ∧
    Controlled i (fun x => p.eval₂ i x = q.eval₂ i x) := by
  obtain ⟨s, hs⟩ := sign_cells i (split (p-q))
  simp only [SameSign, eval₂_sub, sub_lt_zero, sub_pos] at hs
  exact ⟨⟨s, fun x y h => (hs x y h).1⟩,
    ⟨s, fun x y h => same_eq (hs x y h).1 (hs x y h).2⟩⟩

theorem field_mid : Interior A := by
  intro a b h
  refine ⟨(a+b)/2, (lt_div_iff₀ zero_lt_two).mpr ?_, (div_lt_iff₀ zero_lt_two).mpr ?_⟩
  · rw [mul_two]; exact add_lt_add_left h _
  · rw [mul_two]; exact add_lt_add_right h _

/-- Polynomial normal form of a quantifier-free ordered-ring matrix. -/
theorem field_witness (i : A →+* B) (hi : StrictMono i) (split : ∀ p : A[X], Factored p)
    (f : Form A[X]) {b : B} (hb : Holds (fun p x => p.eval₂ i x) b f) :
    ∃ a, Holds (fun p x => p.eval x) a f :=
  reflect_formula hi field_mid zero_lt_one (fun _ a => eval₂_at_apply i a)
    (controlled_formula (ev := fun p x => p.eval₂ i x) (field_atoms i split) f) hb

/-- Parameters include both named constants 0 and 1. -/
inductive RingTerm (A : Type*) where
  | param (a : A)
  | var
  | plus (p q : RingTerm A)
  | neg (p : RingTerm A)
  | times (p q : RingTerm A)

def RingTerm.ev (i : A →+* B) : RingTerm A → B → B
  | .param a, _ => i a
  | .var, x => x
  | .plus p q, x => p.ev i x + q.ev i x
  | .neg p, x => -(p.ev i x)
  | .times p q, x => p.ev i x * q.ev i x

noncomputable def RingTerm.poly : RingTerm A → A[X]
  | .param a => C a
  | .var => X
  | .plus p q => p.poly + q.poly
  | .neg p => -p.poly
  | .times p q => p.poly * q.poly

theorem polynomial_form (i : A →+* B) (p : RingTerm A) (x : B) :
    p.ev i x = p.poly.eval₂ i x := by
  induction p <;> simp_all only [RingTerm.ev, RingTerm.poly, eval₂_C, eval₂_X,
    eval₂_add, eval₂_neg, eval₂_mul]

theorem ring_witness (i : A →+* B) (hi : StrictMono i) (split : ∀ p : A[X], Factored p)
    (f : Form (RingTerm A)) {b : B} (hb : Holds (RingTerm.ev i) b f) :
    ∃ a, Holds (RingTerm.ev (RingHom.id A)) a f := by
  have atoms (p q : RingTerm A) :
      Controlled i (fun x => p.ev i x < q.ev i x) ∧
      Controlled i (fun x => p.ev i x = q.ev i x) := by
    simp only [polynomial_form]
    exact field_atoms i split p.poly q.poly
  refine reflect_formula hi field_mid zero_lt_one ?_ (controlled_formula atoms f) hb
  intro p a
  induction p <;> simp_all only [RingTerm.ev, RingHom.id_apply, map_add, map_neg, map_mul]

theorem wrong_ray : 0 < 1 - (0 : ℚ)^2 ∧ 1 - (1 : ℚ)^2 = 0 ∧
    1 - (-1 : ℚ)^2 = 0 ∧ ¬ 0 < 1 - (2 : ℚ)^2 := by
  norm_num

end Dissertation.ClusterG
