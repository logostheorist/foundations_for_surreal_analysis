import SurrealAnalysis.NormalForms.P2Hahn
import SurrealAnalysis.NormalForms.P2CuestaReal

/-! The exact partial sums and two-sided limit cut of Fact 1(3–4),
and the relation between truncation and simplicity at the end of §2.3. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.Cuesta
open Scale (coeff)

theorem truncation_order {x y : Surreal.{u}} (h : Truncation x y) :
    (x = y ∨ Prior x y) ∧ (x ≠ y → Prior x y) :=
  ⟨(eq_or_ne x y).imp_right fun ne => ⟨truncation_prefix h,ne⟩,
    fun ne => ⟨truncation_prefix h,ne⟩⟩

theorem truncation_converse_fails :
    Prior (1 : Surreal.{u}) 2 ∧ ¬Truncation (1 : Surreal.{u}) 2 := by
  have p : Between (⟨{0},∅⟩ : Sides.{u}) 2 := by
    refine ⟨?_,fun _ h => False.elim h⟩
    rintro _ rfl
    exact zero_lt_two
  refine ⟨⟨?_,one_lt_two.ne⟩,?_⟩
  · exact (realization_cone first_positive).2.1 p
  rintro ⟨e,h⟩
  have c := Scale.weak_coeff (2 : Surreal.{u}) e unitScale
  have b : coeff (1 : Surreal.{u}) unitScale = 1 := by
    rw [← unit_val]
    exact Scale.coeff_one _
  rw [h,b,← one_add_one_eq_two,Scale.coeff_add,Pi.add_apply,b] at c
  split at c <;> norm_num at c

theorem grid_real (e : Scale.{u}) (q : Dyad) : q.scaled e = e.val * real q.value := by
  symm
  exact dyadic_eq_grid e (n := q.n) (k := q.k)
    (div_mul_cancel₀ _ (pow_pos zero_lt_two _).ne')

theorem approx {a b : ℝ} (l : a < b) : ∃ n : ℕ, 1 / (2:ℝ)^n < b-a := by
  obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr l) (show (1:ℝ)/2 < 1 by norm_num)
  exact ⟨n,by simpa [div_pow] using h⟩

namespace Series
variable (s : Series.{u})

theorem add_term (i : s.Ix) :
    s.partialSum (Order.succ i.val) =
      s.partialSum i.val + omegaMap (s.exponent i) * real (s.scalar i) := by
  rw [sum_succ,pure_eq,s.index_value]

def point (i : s.Ix) (r : ℝ) := s.partialSum i.val + omegaMap (s.exponent i) * real r

theorem point_strict (i : s.Ix) : StrictMono (s.point i) := by
  intro a b h
  unfold point
  rw [← s.index_value]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (real_strict h) (s.scale i).pos) _

theorem point_bounds (i : s.Ix) (r : ℝ) :
    (r < s.scalar i → s.point i r < s.total) ∧
    (s.scalar i < r → s.total < s.point i r) := by
  have p := s.dyadic_recursion s.size
  constructor
  · intro h
    obtain ⟨q,l,b⟩ := dense_dyads h
    apply (s.point_strict i l).trans
    apply p.1.1
    refine ⟨⟨(i,q),i.property,b⟩,?_⟩
    change _ + q.scaled (s.scale i) = s.point i q.value
    rw [grid_real,s.index_value]
    rfl
  · intro h
    obtain ⟨q,l,b⟩ := dense_dyads h
    apply lt_of_lt_of_le _ (s.point_strict i b).le
    apply p.1.2
    refine ⟨⟨(i,q),i.property,l⟩,?_⟩
    change _ + q.scaled (s.scale i) = s.point i q.value
    rw [grid_real,s.index_value]
    rfl

def limitCut : Sides.{u} :=
  ⟨Set.range fun k : s.Ix × ℕ => s.point k.1 (s.scalar k.1 - 1/2^k.2),
   Set.range fun k : s.Ix × ℕ => s.point k.1 (s.scalar k.1 + 1/2^k.2)⟩

theorem limit_small : Small.{u} s.limitCut.L ∧ Small.{u} s.limitCut.R := by
  unfold limitCut
  dsimp
  unfold Ix
  exact ⟨small_range _,small_range _⟩

theorem limit_domination :
    Dominates s.limitCut (s.cut s.size (fun i => s.partialSum i.val)) := by
  constructor
  · rintro _ ⟨⟨⟨i,q⟩,_,h⟩,rfl⟩
    change q.value < s.scalar i at h
    obtain ⟨n,l⟩ := approx h
    refine ⟨_,⟨(i,n),rfl⟩,?_⟩
    change s.partialSum i.val + q.scaled (s.scale i) ≤ s.point i (s.scalar i - 1/2^n)
    rw [grid_real,s.index_value]
    exact (s.point_strict i (show q.value < s.scalar i - 1/2^n by linarith)).le
  · rintro _ ⟨⟨⟨i,q⟩,_,h⟩,rfl⟩
    change s.scalar i < q.value at h
    obtain ⟨n,l⟩ := approx h
    refine ⟨_,⟨(i,n),rfl⟩,?_⟩
    change s.point i (s.scalar i + 1/2^n) ≤ s.partialSum i.val + q.scaled (s.scale i)
    rw [grid_real,s.index_value]
    exact (s.point_strict i (show s.scalar i + 1/2^n < q.value by linarith)).le

/-- This argument also works at successor length and at zero. -/
theorem limit_formula : Presents s.limitCut s.total := by
  apply cofinal_value (s.dyadic_recursion s.size) s.limit_domination
  constructor
  · rintro _ ⟨⟨i,n⟩,rfl⟩
    exact (s.point_bounds i _).1 (sub_lt_self _ (one_div_pos.mpr (pow_pos zero_lt_two n)))
  · rintro _ ⟨⟨i,n⟩,rfl⟩
    exact (s.point_bounds i _).2 (lt_add_of_pos_right _ (one_div_pos.mpr (pow_pos zero_lt_two n)))

end Series
end Dissertation.Phase2.NormalForm
