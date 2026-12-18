import SurrealAnalysis.Limits.P2CuestaLimitLaws
import SurrealAnalysis.Ordinals.P2CuestaOmega

/-! §2.4.3. The full omega-square example at zero. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.SurdReview Dissertation.B025 Dissertation.CutReview Dissertation.Limits
variable {x y z a b : Surreal.{u}}

def omegaSquare (x : Surreal.{u}) := omegaMap (x^2)

theorem zero_eval : omegaSquare (0 : Surreal.{u}) = 1 := by simp [omegaSquare,om_zero]

theorem one_eval : omegaSquare (1 : Surreal.{u}) = omegaMap 1 := by simp [omegaSquare]

theorem nonzero_infinite (h : x ≠ 0) : omegaSquare x ∈ infinityCut.R :=
  infinite_value (sq_pos_of_ne_zero h)

theorem omega_square_pair : pair omegaSquare (0 : Surreal.{u}) = infinityCut := by
  apply (gap_approach infinity_gap).mpr
  unfold omegaSquare
  simpa only [sq] using omega_square_gap.{u}

theorem infinity_width (l : x ∈ infinityCut.L) (r : y ∈ infinityCut.R) :
    1 < y-x := by
  obtain ⟨n,hn⟩ := l
  rw [lt_sub_iff_add_lt,← Nat.cast_one (R := Surreal.{u})]
  exact (add_le_add_left hn (↑(1:ℕ):Surreal.{u})).trans_lt (by rw [← Nat.cast_add]; exact r (1+n))

theorem omega_square_halving (h : 0 < x) (n : ℕ) :
    2 * omegaSquare (x/2) < omegaSquare x ∧
    omegaSquare (x/2) < omegaSquare x - omegaSquare (x/2) ∧
    (n : Surreal.{u}) < omegaSquare (x/2) := by
  have v := omega_multiple_lt
    (pow_lt_pow_left (half_lt_self h) (half_pos h).le (by decide : (2:ℕ) ≠ 0)) 2
  rw [Nat.cast_ofNat,mul_comm] at v
  exact ⟨v,by rw [lt_sub_iff_add_lt,← two_mul]; exact v,nonzero_infinite (half_pos h).ne' n⟩

theorem omega_square_not_cauchy : ¬ CauchyAt omegaSquare (0 : Surreal.{u}) := by
  unfold omegaSquare
  simpa only [sq] using omega_square_failure.{u}

theorem omega_square_fiber :
    omegaSquare.{u} ⁻¹' infinityCut.L = {0} := by
  ext x
  constructor
  · intro h
    by_contra ne
    exact (infinity_gap.1 _ h _ (nonzero_infinite ne)).false
  · rintro rfl
    rw [Set.mem_preimage,zero_eval]
    exact ⟨1,by simp⟩

theorem omega_square_misses :
    omegaSquare (0 : Surreal.{u}) < 2 ∧ 2 < omegaSquare (1 : Surreal.{u}) ∧
    ∀ x : Surreal.{u}, omegaSquare x ≠ 2 := by
  have h : omegaSquare (0 : Surreal.{u}) < 2 := by rw [zero_eval]; norm_num
  refine ⟨h,by simpa using nonzero_infinite (one_ne_zero : (1 : Surreal.{u}) ≠ 0) 2,fun x => ?_⟩
  by_cases k : x = 0
  · exact k ▸ h.ne
  exact (show (2 : Surreal.{u}) < omegaSquare x by simpa using nonzero_infinite k 2).ne'

theorem omega_square_discontinuous : ¬ AtPoint omegaSquare (0 : Surreal.{u}) := by
  intro p
  obtain ⟨t,ht,u⟩ := p 1 zero_lt_one
  have k := u (t/2) (by rw [zero_sub,abs_neg,abs_of_pos (half_pos ht)]; exact half_lt_self ht)
  rw [zero_eval,abs_lt] at k
  have h : (2 : Surreal.{u}) < omegaSquare (t/2) := by
    simpa using nonzero_infinite (half_pos ht).ne' 2
  linarith

end Dissertation.Phase2.Cuesta
