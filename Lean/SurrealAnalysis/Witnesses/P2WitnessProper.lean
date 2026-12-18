import SurrealAnalysis.Hulls.P2WitnessAlgebraic
import SurrealAnalysis.Transfer.Avoidance
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable

/-! A proper initial subtree where birthday does not test membership.
Use one third as the nondyadic algebraic witness. A transcendental
real of the same birthday exists by countability of the union of the
root sets of rational polynomials. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Proper
open Dissertation.B045 Dissertation.B060 Dissertation.SurdReview
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Facts
open Polynomial Ordinal

theorem rational (q : ℚ) : IsAlgebraic ℚ (q : ℝ) := by
  have a := isAlgebraic_algebraMap (A := ℝ) q
  have e : algebraMap ℚ ℝ q = (q : ℝ) := by simp
  rwa [e] at a

theorem dyadic_alg {r : ℝ} (h : dyadic r) : IsAlgebraic ℚ r := by
  obtain ⟨n,k,h⟩ := h
  have e : r = (((k : ℚ) / 2^n : ℚ) : ℝ) := by
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat]
    exact (eq_div_iff (by positivity)).mpr h
  exact e ▸ rational _

theorem third : ¬ dyadic (1/3) := by
  rintro ⟨n,k,e⟩
  have h : (2 : ℤ)^n = 3*k := by
    have u : (2 : ℝ)^n = 3*(k : ℝ) := by linarith
    exact_mod_cast u
  have v : (3 : ℤ) ∣ 2^n := ⟨k,h⟩
  have a := Int.natAbs_dvd_natAbs.mpr v
  rw [Int.natAbs_pow] at a
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow a)

theorem transcendental : ∃ r : ℝ, ¬IsAlgebraic ℚ r := by
  haveI : Countable ℚ[X] :=
    Function.Injective.countable (β := ℕ →₀ ℚ) (show Function.Injective (fun p : ℚ[X] => (p.toFinsupp : ℕ →₀ ℚ)) from
      Polynomial.toFinsupp_injective)
  let S := ⋃ p : ℚ[X], {r | r ∈ (p.map (algebraMap ℚ ℝ)).roots}
  have c : S.Countable := Set.countable_iUnion fun _ => Multiset.finite_toSet _ |>.countable
  obtain ⟨x,_,h⟩ := B064.avoid 0 1 zero_lt_one S c
  refine ⟨x,?_⟩
  rintro ⟨p,nz,e⟩
  exact h (Set.mem_iUnion.mpr ⟨p,(mem_roots (map_ne_zero nz)).mpr
    (show eval x (p.map (algebraMap ℚ ℝ)) = 0 from by rwa [eval_map,← aeval_def])⟩)

def algebraics : Set Surreal.{u} := {x | ∃ r : ℝ, IsAlgebraic ℚ r ∧ x = real r}

theorem initial {x y : Surreal.{u}} (h : Prior x y) (a : y ∈ algebraics) : x ∈ algebraics := by
  obtain ⟨r,_,rfl⟩ := a
  obtain ⟨s,q,e⟩ := (finite_iff_dyadic x).mp ((prior_shorter h).trans_le (real_length r))
  exact ⟨s,dyadic_alg q,e⟩

theorem same_birthday :
    ∃ x ∈ algebraics.{u}, ∃ y : Surreal.{u}, y ∉ algebraics ∧ length x = omega0 ∧
      length y = omega0 := by
  obtain ⟨r,h⟩ := transcendental
  have a : IsAlgebraic ℚ (1/3 : ℝ) := by simpa using rational (1/3)
  refine ⟨real (1/3),⟨_,a,rfl⟩,real r,?_,(real_nondyadic _).mpr third,
    (real_nondyadic _).mpr (mt dyadic_alg h)⟩
  rintro ⟨q,b,e⟩
  exact h ((real.injective e).symm ▸ b)

theorem not_whole (T : Ordinal.{u}) : ¬ ∀ x, x ∈ algebraics ↔ length x < T := by
  obtain ⟨x,h,y,k,e,d⟩ := same_birthday.{u}
  intro m
  exact k ((m _).mpr (d.trans_lt (e.symm.trans_lt ((m _).mp h))))

end Dissertation.Phase2.Witness.Proper
