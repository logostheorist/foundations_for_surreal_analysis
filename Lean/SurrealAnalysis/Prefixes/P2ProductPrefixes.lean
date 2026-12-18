import SurrealAnalysis.Surds.P2Surds
import SurrealAnalysis.Surds.ArithmeticConventions

/-! §4.2 and addendum 13. Keep the reduction to a uniform bound
independent of a pure-pair birthday estimate. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero rho rho_neg leading leading_mono)
open Scale (active term)
open Ordinal _root_.Order
open scoped NaturalOps
variable {x y : Surreal.{u}}

theorem power_product (a : x ≠ 0) (b : y ≠ 0) :
    ∃ d : Ordinal.{u}, rho x ⨳ rho y = omega0 ^ d := by
  have px := mt Signs.length_eq_zero_iff.mp a
  have py := mt Signs.length_eq_zero_iff.mp b
  unfold rho leading
  rw [if_neg px,if_neg py]
  exact ⟨_,natural_powers _ _⟩

def UniformPrefixes (x y : Surreal.{u}) :=
  ∃ n : ℕ, ∀ i < nu (x*y), length (takeTerms (x*y) i) ≤ (rho x ⨳ rho y) * n

theorem from_terms (a : x ≠ 0) (b : y ≠ 0)
    (h : ∀ e ∈ active (x*y), rho (term (x*y) e) ≤ rho x ⨳ rho y) :
    rho (x*y) ≤ rho x ⨳ rho y ↔ UniformPrefixes x y := by
  obtain ⟨d,q⟩ := power_product a b
  unfold UniformPrefixes
  rw [q]
  exact uniform_iff_sharp (fun e m => (h e m).trans_eq q)

theorem prefix_iff (a : x ≠ 0) (b : y ≠ 0) :
    rho (x*y) ≤ rho x ⨳ rho y ↔ UniformPrefixes x y :=
  from_terms a b (fun e _ => B052.collected_surd x y e)

/-- A weaker premise than the pure-pair birthday statement suffices
for the prefix reduction. The one-step estimate uses only smaller products. -/
def Smaller (x y : Surreal.{u}) :=
  ∀ u v : Surreal.{u}, length u ♯ length v < length x ♯ length y →
    rho (u*v) ≤ rho u ⨳ rho v

theorem smaller_head (ih : Smaller x y) (sx : Saves x) (sy : Saves y)
    {e : Scale.{u}} (he : e ∈ active (x*y)) :
    rho (e.weak.trunc (x*y)) < rho x ⨳ rho y := by
  obtain ⟨a,ha,b,hb,r⟩ := product_support he
  have ax := (Scale.grows ha).trans_le (a.strict.shorter x)
  have by' := (Scale.grows hb).trans_le (b.strict.shorter y)
  have px := (Ordinal.zero_le _).trans_lt (sx a ha)
  have py := (Ordinal.zero_le _).trans_lt (sy b hb)
  have s := nmul_lt_nmul_of_pos_right (sx a ha) py
  have t := nmul_lt_nmul_of_pos_left (sy b hb) px
  have v := (ih _ _ (nadd_lt_nadd_right ax (length y))).trans_lt s
  have w := (ih _ _ (nadd_lt_nadd_left by' (length x))).trans_lt t
  have q := (ih _ _ (nadd_lt_nadd_of_lt_of_le ax by'.le)).trans_lt
    ((nmul_le_nmul_left (sy b hb).le _).trans_lt s)
  rw [← show scaleProduct a b = e from Scale.ext_val r,corner]
  apply lt_of_le_of_lt (leading_mono (Ball.shorter _ _))
  change rho (_ - _) < _
  rw [sub_eq_add_neg]
  apply lt_of_le_of_lt (rho_add _ _)
  rw [rho_neg]
  exact max_lt ((rho_add _ _).trans_lt (max_lt v w)) q

theorem retains_head (a : x ≠ 0) (b : y ≠ 0) (ih : Smaller x y)
    (h : ∀ e ∈ active (x*y), rho (term (x*y) e) ≤ rho x ⨳ rho y)
    (f : rho x ⨳ rho y < rho (x*y)) :
    (∃ e ∈ active x, rho (e.weak.trunc x) = rho x) ∨
      (∃ e ∈ active y, rho (e.weak.trunc y) = rho y) := by
  by_contra! bad
  have sx : Saves x := fun e m => lt_of_le_of_ne (leading_mono (e.weak.shorter x)) (bad.1 e m)
  have sy : Saves y := fun e m => lt_of_le_of_ne (leading_mono (e.weak.shorter y)) (bad.2 e m)
  obtain ⟨d,q⟩ := power_product a b
  apply f.not_le
  apply (from_terms a b h).mpr
  refine ⟨1,(prefix_bound _ _).mpr ?_⟩
  intro e he
  rw [Nat.cast_one,mul_one,q]
  exact (below_power.mp ((smaller_head ih sx sy he).trans_eq q)).le

/-- At any proper split the residual keeps the entire birthday.
Only the smaller-measure induction and the residual estimate enter. -/
theorem residual_retained (ih : Smaller x y) (f : rho x ⨳ rho y < rho (x*y))
    (K : Ball.{u}) (k : length (K.trunc x) < length x) :
    length (x-K.trunc x) = length x := by
  apply (residual_length x K).eq_of_not_lt
  intro l
  have step (z : Surreal.{u}) (m : length z < length x) :
      rho (z*y) ≤ rho x ⨳ rho y :=
    (ih _ _ (nadd_lt_nadd_right m _)).trans (nmul_le_nmul_right (leading_mono m.le) _)
  have h := (rho_add _ _).trans (max_le (step _ l) (step _ k))
  rw [← add_mul,sub_add_cancel] at h
  exact f.not_le h

end Dissertation.Phase2.Measures
