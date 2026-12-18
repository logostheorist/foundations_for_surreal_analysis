import SurrealAnalysis.Runs.P2SignOmegaLimit

/-! Scope checks for the fixed-point test and the higher Veblen display.
The ordinal inputs of the hierarchy are B060.phi. The tests of a candidate
surreal function state exactly which properties of that function they use. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Fixed
open Dissertation.B045 (phi phi_zero)
open Dissertation.Phase2.Signs.OmegaLimit
open Ordinal Order

def Growth (x : Surreal.{u}) :=
  ∀ i : Ordinal.{u}, (⨆ j : Set.Iio i, alpha x j) < alpha x i

/-- Strict growth fails at the very first padded index. -/
theorem no_growth (x : Surreal.{u}) : ¬Growth x := by
  intro h
  have g := h (phi x)
  rw [(zero_padding x le_rfl).1] at g
  exact g.not_le (Ordinal.zero_le _)

/-- If the premise also ranges over all ordinals it cannot hold for a map
with strictly increasing g, even if g(0) is zero. -/
theorem impossible_all_indices (f : Surreal.{u} → Surreal.{u})
    (g : Ordinal.{u} → Ordinal.{u}) (hg : StrictMono g) :
    ¬ (∀ x i, alpha (f x) i = g (gamma x i)) := by
  intro h
  let x := alternating.{u}
  let i := phi (f x)
  have p : alpha x 0 = 1 := by
    have m := middles alternating_spec.{u} 0
    simp at m
    simp [alpha, x, m]
  have v : 0 < ordinalSum (alpha x) (succ 0) := by rw [sum_succ,p,sum_zero]; simp
  have a : 0 < gamma x i :=
    v.trans_le (sum_mono _ (succ_le_iff.mpr (succ_pos i)))
  have b := (Ordinal.zero_le (g 0)).trans_lt (hg a)
  rw [← h x i, (zero_padding (f x) (show phi (f x) ≤ i from le_rfl)).1] at b
  exact lt_irrefl _ b

/-- The ordinal exponent in the minus length is arbitrary here. No choice
of that exponent can correct the empty input or the reversed nonempty pair. -/
def higher (δ q : Ordinal.{u}) (x : Surreal.{u}) :=
  joinPairs (fun i => Dissertation.B060.phi δ (gamma x i))
    (fun i => (Dissertation.B060.phi δ (gamma x i)) ^ q * beta x i) (phi x)

variable {δ : Ordinal.{u}} (q : Ordinal.{u})

theorem higher_zero : higher δ q 0 = 0 := by
  rw [higher,phi_zero,empty_join]

theorem higher_zero_disagrees (h : 1 < δ) :
    higher δ q 0 ≠ toSurreal (Dissertation.B060.phi δ 0) := by
  rw [higher_zero,← Dissertation.B049.emb_zero]
  exact (toSurreal.lt_iff_lt.mpr (Dissertation.B060.phi_pos (zero_lt_one.trans h) 0)).ne

theorem higher_reversed (h : 1 < δ) :
    higher δ q alternating < higher δ q extended := by
  rw [higher,higher,count_alternating,count_extended]
  apply join_lt (lt_succ _)
  · intro i l; rw [gamma_agree _ l]
  · intro i l; rw [gamma_agree _ l,beta_agree _ l]
  exact Dissertation.B060.phi_pos (zero_lt_one.trans h) _

theorem higher_nonzero (h : 1 < δ) (f : Surreal.{u} → Surreal.{u}) (hf : StrictMono f) :
    ¬ (∀ x, x ≠ 0 → f x = higher δ q x) := by
  intro p
  have t := hf extended_lt.{u}
  rw [p _ nonzero_obstruction.1,p _ nonzero_obstruction.2.1] at t
  exact (higher_reversed q h).not_le t.le

end Dissertation.Phase2.Signs.Fixed
