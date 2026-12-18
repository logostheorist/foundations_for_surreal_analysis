import SurrealAnalysis.Exponential.P2ExpScaleLaw
import SurrealAnalysis.NormalForms.P2HahnCuts
import SurrealAnalysis.Nested.P2SeriesTruncation

/-! Transfer the dyadic grid at every prefix, without assuming a
coefficient formula for arbitrary real multiples. -/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm.Series
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B025
open Dissertation.CutReview Cuesta Signs.Growth Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "W" => omegaMap
variable {x y z a b w : Surreal.{u}} {s : Series.{u}} {v : Ordinal.{u}}

theorem times_nat (h : E x = W y) (n : ℕ) : E (x*n) = W (y*n) := by
  rw [exp_multiple,h,← omega_nsmul,nsmul_eq_mul,mul_comm y]

theorem times_int (h : E x = W y) (k : ℤ) : E (x*k) = W (y*k) := by
  cases k with
  | ofNat n => exact_mod_cast times_nat h n
  | negSucc n =>
    rw [Int.cast_negSucc,mul_neg,mul_neg,omega_neg]
    exact eq_inv_of_mul_eq_one_left (by rw [← times_nat h,← addition,neg_add_cancel,at_zero])

theorem times_dyad (h : E x = W y) (q : Dyad) :
    E (x*real q.value) = W (y*real q.value) := by
  have t (z : Surreal.{u}) : z*real q.value*↑(2^q.n : ℕ) = z*q.k := by
    rw [Dyad.value,map_div₀,map_intCast,map_pow,map_ofNat,Nat.cast_pow,Nat.cast_ofNat,
      mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have u : ∀ a b : Surreal.{u}, 0 < a → 0 < b → a^(2^q.n : ℕ) = b^(2^q.n : ℕ) → a = b := by
    intro a b pa pb eq
    rcases lt_trichotomy a b with l|l|l
    · exact ((pow_lt_pow_left l pa.le (by positivity : (2:ℕ)^q.n ≠ 0)).ne eq).elim
    · exact l
    exact ((pow_lt_pow_left l pb.le (by positivity : (2:ℕ)^q.n ≠ 0)).ne eq.symm).elim
  apply u _ _ (exponential.1 _) (omega_pos _)
  rw [← exp_multiple,t,← omega_nsmul,nsmul_eq_mul,mul_comm (↑(2^q.n : ℕ) : Surreal.{u}),t]
  exact times_int h q.k

def earlier (s : Series.{u}) (p : s.PureInput) (v : Ordinal.{u}) :=
  ∀ i : s.Ix, i.val < v → E (s.partialSum i.val) = W ((s.pushG p).partialSum i.val)

theorem mapped_point {p : s.PureInput} (h : earlier s p v) (i : s.Ix) (l : i.val < v)
    (q : Dyad) : E (s.point i q.value) = W ((s.pushG p).point i q.value) := by
  rw [point,point,addition,omega_add,h i l,times_dyad (scale_law _ (p i))]
  rfl

theorem gap_scale (h : E x = W a) (k : E y = W b) (l : x < y) :
    ¬ Dom (y-x) 1 := by
  intro d
  have u := finite_shift d
  rw [h,k] at u
  have v := exponential.2.1 l
  rw [h,k] at v
  exact (om_strict.lt_iff_lt.mp v).not_le (omega_dom.mp u)

end Dissertation.Phase2.NormalForm.Series
