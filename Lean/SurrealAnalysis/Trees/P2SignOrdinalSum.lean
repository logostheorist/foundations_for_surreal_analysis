import SurrealAnalysis.Passing.Passing
import SurrealAnalysis.Pairs.PairComplexity

/-! §1.1. Append powers from left to right. Each new power divides the
entire prefix, so Hessenberg addition agrees with ordinary addition. -/
noncomputable section
universe u
namespace Dissertation.Phase2.OrdinalSum
open Ordinal Dissertation.B045 Dissertation.B049 Dissertation.SurdReview
open scoped NaturalOps

theorem append_power {x d : Ordinal.{u}} (h : omega0 ^ d ∣ x) :
    x ♯ omega0 ^ d = x + omega0 ^ d := by
  have p := (opow_pos d omega0_pos).ne'
  refine le_antisymm ((block_bound p (principal_natural d) _ _).trans ?_) (add_le_nadd _ _)
  rw [block,Ordinal.div_self p,nadd_one,Ordinal.mod_eq_zero_of_dvd h,
    Ordinal.mod_eq_zero_of_dvd (dvd_refl _),nadd_zero,add_zero,Ordinal.mul_succ,Ordinal.div_mul_cancel p h]

theorem prefix_sum (l : List Ordinal.{u}) (hl : l.Pairwise (· ≥ ·))
    (x : Ordinal.{u}) (hx : ∀ d ∈ l, omega0 ^ d ∣ x) :
    toSurreal (x + (l.map fun d => omega0 ^ d).sum) =
      toSurreal x + (l.map fun d => omegaMap (toSurreal d)).sum := by
  induction l generalizing x with
  | nil => simp
  | cons d l ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hl
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,← add_assoc,← add_assoc,
      ih hs _ (fun e he => _root_.dvd_add (hx e (.tail _ he)) (opow_dvd_opow _ (hd e he))),
      ← append_power (hx d (.head _)),emb_add,Dissertation.Passing.omega_ordinal]

theorem descending_sum (l : List Ordinal.{u}) (hl : l.Pairwise (· ≥ ·)) :
    toSurreal (l.map fun d => omega0 ^ d).sum =
      (l.map fun d => omegaMap (toSurreal d)).sum := by
  simpa using prefix_sum l hl 0 (fun _ _ => dvd_zero _)

end Dissertation.Phase2.OrdinalSum
