import SurrealAnalysis.NormalForms.P2Summable

/-! §3.1, Lemma basicgenefacts (3). The geometric series at 1,
under two possible unrestricted readings of the power series claim. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds
open Dissertation.B045 Dissertation.Phase2.Cuesta

def geometric (x : Surreal.{u}) : ℕ → Surreal := fun i => x^i

theorem geometric_not_summable :
    ¬ Dissertation.Phase2.Summation.Summable (geometric (1 : Surreal.{u})) := by
  intro h
  have a := h.finite unitScale
  have e : Scale.coeff (1 : Surreal.{u}) unitScale = 1 := by
    rw [← unit_val,coeff_of_scale,if_pos rfl]
  have l : Function.support (fun i => Scale.coeff (geometric (1 : Surreal.{u}) i) unitScale)
      = Set.univ := by
    ext
    simp [geometric,e,Function.mem_support]
  rw [l] at a
  exact Set.infinite_univ a

def partialSum (x : Surreal.{u}) (n : ℕ) := ∑ i ∈ Finset.range n, geometric x i

theorem geometric_not_cauchy :
    ¬ ∀ ε : Surreal.{u}, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      |partialSum 1 m - partialSum 1 n| < ε := by
  intro h
  obtain ⟨N,k⟩ := h 1 zero_lt_one
  have v := k (N+1) (Nat.le_succ _) N le_rfl
  simp [partialSum,Finset.sum_range_succ,geometric] at v

theorem geometric_no_limit :
    ¬ ∃ L : Surreal.{u}, ∀ ε : Surreal.{u}, 0 < ε →
      ∃ N, ∀ n ≥ N, |partialSum 1 n - L| < ε := by
  rintro ⟨L,h⟩
  apply geometric_not_cauchy.{u}
  intro ε hp
  obtain ⟨N,k⟩ := h (ε/2) (half_pos hp)
  refine ⟨N,fun m hm n hn => ?_⟩
  have e := add_lt_add (k m hm) (k n hn)
  rw [add_halves,abs_sub_comm _ L] at e
  rw [abs_sub_comm]
  exact (abs_sub_le _ L _).trans_lt (by rwa [add_comm])

end Dissertation.Phase2.Compounds
