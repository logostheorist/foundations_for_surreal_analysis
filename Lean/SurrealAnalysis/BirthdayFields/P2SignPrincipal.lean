import SurrealAnalysis.Runs.P2SignProducts
import SurrealAnalysis.Surds.SurdProduct

/-! Double omega powers give multiplicatively closed strict trees. The
argument uses the proved surd product estimate and ordinary ordinal powers. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B045 (principal_natural)
open Dissertation.B060 (length leading leading_le_self rho)
open Dissertation.SurdReview
open Ordinal _root_.Order
open scoped NaturalOps

variable {a b c d p q : Ordinal.{u}}

theorem leading_bound (h : a < omega0 ^ b) (ne : a ≠ 0) : log omega0 a < b :=
  (opow_lt_opow_iff_right one_lt_omega0).mp ((opow_log_le_self omega0 ne).trans_lt h)

theorem small_factor (h : p < omega0 ^ a)
    (ih : ∀ s < a, omega0 ^ s ⨳ omega0 ^ b ≤ omega0 ^ (s ♯ b)) :
    p ⨳ omega0 ^ b < omega0 ^ (a ♯ b) := by
  by_cases e : p = 0
  · rw [e,zero_nmul]; exact opow_pos _ omega0_pos
  have l := leading_bound h e
  obtain ⟨n,t⟩ := head_multiple p
  rw [leading,if_neg e] at t
  apply lt_of_le_of_lt (nmul_le_nmul_right t _)
  rw [nmul_assoc,nmul_comm (n:Ordinal),← nmul_assoc]
  exact finite_repeat ((ih _ l).trans_lt
    ((opow_lt_opow_iff_right one_lt_omega0).mpr (nadd_lt_nadd_right l _)))
    (principal_natural _) _

theorem natural_power_bound (a b : Ordinal.{u}) :
    omega0 ^ a ⨳ omega0 ^ b ≤ omega0 ^ (a ♯ b) := by
  induction a using Ordinal.induction generalizing b with
  | h a ia =>
    induction b using Ordinal.induction with
    | h b ib =>
      by_contra! l
      obtain ⟨p,h,q,t,u⟩ := lt_nmul_iff.mp l
      have hp : p ⨳ omega0 ^ b < omega0 ^ (a ♯ b) := small_factor h (fun _ l => ia _ l _)
      have hq : omega0 ^ a ⨳ q < omega0 ^ (a ♯ b) := by
        rw [nmul_comm,nadd_comm]
        apply small_factor t
        intro s l
        rw [nmul_comm,nadd_comm]
        exact ib _ l
      exact (principal_natural _ hp hq).not_le (le_self_nadd.trans u)

theorem natural_principal (d : Ordinal.{u}) :
    Principal (· ⨳ ·) (omega0 ^ (omega0 ^ d)) := by
  intro p q h t
  change p ⨳ q < omega0 ^ (omega0 ^ d)
  by_cases pe : p = 0
  · rw [pe,zero_nmul]; exact opow_pos _ omega0_pos
  by_cases qe : q = 0
  · rw [qe,nmul_zero]; exact opow_pos _ omega0_pos
  obtain ⟨m,hm⟩ := head_multiple p
  obtain ⟨n,hn⟩ := head_multiple q
  have l := (nmul_le_nmul_right hm q).trans (nmul_le_nmul_left hn _)
  rw [leading,if_neg pe,leading,if_neg qe,nmul_assoc,← nmul_assoc (m:Ordinal),
    nmul_comm (m:Ordinal),nmul_assoc,← nmul_assoc,← nmul_assoc] at l
  have v := principal_natural d (leading_bound h pe) (leading_bound t qe)
  have z := (natural_power_bound _ _).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr v)
  exact l.trans_lt (finite_repeat (finite_repeat z (principal_natural _) _) (principal_natural _) _)

def towerBound (d : Ordinal.{u}) := omega0 ^ (omega0 ^ d)

theorem tower_mono : StrictMono towerBound.{u} := fun _ _ h =>
  (opow_lt_opow_iff_right one_lt_omega0).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr h)

theorem tower_one (d : Ordinal.{u}) : 1 < towerBound d := by
  simpa only [opow_zero] using (opow_lt_opow_iff_right one_lt_omega0).mpr
    (opow_pos d omega0_pos)

theorem tower_mul {x y : Surreal.{u}} (h : length x < towerBound d) (t : length y < towerBound d) :
    length (x*y) < towerBound d :=
  below_power.mp ((Dissertation.B052.surd_product _ _).trans_lt
    (natural_principal _ (below_power.mpr h) (below_power.mpr t)))

theorem tower_add {x y : Surreal.{u}} (h : length x < towerBound d) (t : length y < towerBound d) :
    length (x+y) < towerBound d :=
  (Dissertation.B060.length_add_le _ _).trans_lt (principal_natural _ h t)

end Dissertation.Phase2.Signs.Facts
