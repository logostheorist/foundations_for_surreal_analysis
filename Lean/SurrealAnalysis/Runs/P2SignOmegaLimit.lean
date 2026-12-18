import SurrealAnalysis.Runs.P2SignOmegaZero
import SurrealAnalysis.Pairs.P2SignPairsCompare
import SurrealAnalysis.Trees.P2SignTree

/-! A nonempty limit test of `signsequencetheorem`.
The two words agree for ω places. Appending minus decreases the input,
but the displayed formula adds a nonempty plus run to the output. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.OmegaLimit
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.SurdReview (omegaMap)
open Dissertation.CutReview (om_strict)
open Ordinal Order Pairs

open scoped Classical in
def alternating : Surreal.{u} :=
  realize ⟨omega0,fun j => decide (∃ n : ℕ, j.val = ↑(2*n))⟩

def extended : Surreal.{u} := child alternating false

theorem length_alternating : length alternating.{u} = omega0 := length_realize _

theorem length_extended : length extended.{u} = succ omega0 := by
  rw [extended,length_child,length_alternating,Ordinal.add_one_eq_succ]

theorem extended_lt : extended.{u} < alternating := by
  have h := child_immediate alternating.{u} false
  exact compare_at_minus (Dissertation.SurdReview.prior_shorter h.1) h.1.1.2 (last_sign _ _)

def Alternating (x : Surreal.{u}) :=
  omega0 ≤ length x ∧ ∀ n : ℕ, (word x).plus ↑(2*n) = true ∧ (word x).plus ↑(2*n+1) = false

theorem alternating_spec : Alternating alternating.{u} := by
  classical
  let s : Sequence.{u} := ⟨omega0,fun j => decide (∃ n : ℕ, j.val = ↑(2*n))⟩
  have e (n : ℕ) : (word (realize s)).plus n = true ↔ ∃ k : ℕ, (n : Ordinal.{u}) = ↑(2*k) := by
    rw [realize_sign s n (show (n : Ordinal.{u}) < omega0 from lt_omega0.mpr ⟨n,rfl⟩)]
    exact decide_eq_true_eq.to_iff
  refine ⟨length_alternating.ge,fun n => ⟨(e _).mpr ⟨n,rfl⟩,Bool.eq_false_of_not_eq_true ?_⟩⟩
  intro h
  obtain ⟨k,hk⟩ := (e _).mp h
  have ne : 2*n+1 = 2*k := Nat.cast_injective hk
  omega

theorem extended_spec : Alternating extended.{u} := by
  have e (n : ℕ) : (word extended.{u}).plus n = (word alternating).plus n :=
    ((child_immediate alternating false).1.1.2 n
      ((lt_omega0.mpr ⟨n,rfl⟩).trans_eq length_alternating.symm)).symm
  refine ⟨(le_succ _).trans_eq length_extended.symm,fun n => ?_⟩
  rw [e,e]
  exact alternating_spec.2 n

private theorem seek_next {w : Word.{u}} {b : Bool} {i : Ordinal.{u}} (h : succ i < w.len)
    (p : w.plus i ≠ b) (q : w.plus (succ i) = b) : seek w b i = succ i := by
  have a := seek_spec (b := b) ((lt_succ _).trans h).le
  refine le_antisymm (csInf_le' (s := {k | i ≤ k ∧ (k = w.len ∨ w.plus k = b)})
    ⟨le_succ _,.inr q⟩) (succ_le_iff.mpr (lt_of_le_of_ne a.1 fun e => ?_))
  exact p ((congrArg w.plus e).trans (a.2.2 (e.symm.trans_lt ((lt_succ _).trans h))))

variable {x : Surreal.{u}}

private theorem finite_lt (a : Alternating x) (k : ℕ) : (k : Ordinal) < (word x).len :=
  (lt_omega0.mpr ⟨k,rfl⟩).trans_le a.1

theorem starts (a : Alternating x) (n : ℕ) : start (word x) n = ↑(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := seek_next (w := word x) (b := false) (i := ↑(2*n))
      (by rw [← Ordinal.natCast_succ]; exact finite_lt a _)
      (by rw [(a.2 n).1]; decide) (by rw [← Ordinal.natCast_succ]; exact (a.2 n).2)
    have e : (2*n+1).succ = 2*(n+1) := by omega
    have r := seek_next (w := word x) (b := true) (i := ↑(2*n+1))
      (by rw [← Ordinal.natCast_succ]; exact finite_lt a _)
      (by rw [(a.2 n).2]; decide) (by rw [← Ordinal.natCast_succ,e]; exact (a.2 (n+1)).1)
    rw [Ordinal.natCast_succ,start_succ, ih, Pairs.next, q, ← Ordinal.natCast_succ,r,
      ← Ordinal.natCast_succ,e]

theorem middles (a : Alternating x) (n : ℕ) : middle (word x) n = ↑(2*n+1) := by
  rw [middle,starts a,Ordinal.natCast_succ]
  exact seek_next (by rw [← Ordinal.natCast_succ]; exact finite_lt a _)
    (by rw [(a.2 n).1]; decide) (by rw [← Ordinal.natCast_succ]; exact (a.2 n).2)

theorem at_omega (a : Alternating x) : start (word x) omega0 = omega0 := by
  apply le_antisymm
  · rw [start_limit _ isLimit_omega0]
    apply Ordinal.iSup_le
    intro j
    obtain ⟨n,h⟩ := lt_omega0.mp j.property
    rw [h,starts a]
    exact (lt_omega0.mpr ⟨_,rfl⟩).le
  exact le_of_not_gt fun l => l.not_le (progress _ (l.trans_le a.1))

theorem count_alternating : phi alternating.{u} = omega0 := by
  rw [phi, ← size_eq_count]
  apply le_antisymm
  · exact le_of_not_gt fun h =>
      ((active _).mp h).ne ((at_omega alternating_spec).trans length_alternating.symm)
  · apply le_of_not_gt
    intro h
    obtain ⟨n,e⟩ := lt_omega0.mp h
    have t := start_size (word alternating.{u})
    rw [e, starts alternating_spec] at t
    exact (finite_lt alternating_spec _).ne t

theorem count_extended : phi extended.{u} = succ omega0 := by
  apply le_antisymm ((phi_le _).trans_eq length_extended)
  rw [phi,← size_eq_count, succ_le_iff,active]
  exact (at_omega extended_spec).trans_lt ((lt_succ _).trans_eq length_extended.symm)

theorem empty_plus_at_limit : alpha extended.{u} omega0 = 0 := by
  have e : (word extended.{u}).plus omega0 = false := by
    rw [← length_alternating.{u}]
    exact last_sign _ _
  rw [alpha,Ordinal.sub_eq_zero_iff_le,middle,at_omega extended_spec]
  exact csInf_le' (s := {k | omega0 ≤ k ∧ (k = (word extended.{u}).len ∨
    (word extended.{u}).plus k = false)}) ⟨le_rfl,.inr e⟩

theorem alpha_agree (i : Ordinal.{u}) (l : i < omega0) :
    alpha alternating i = alpha extended i := by
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  rw [alpha, alpha, starts alternating_spec, starts extended_spec, middles alternating_spec,
    middles extended_spec]

theorem beta_agree (i : Ordinal.{u}) (l : i < omega0) :
    beta alternating i = beta extended i := by
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  rw [beta,beta,← Ordinal.natCast_succ,starts alternating_spec,starts extended_spec,
    middles alternating_spec,middles extended_spec]

theorem gamma_agree (i : Ordinal.{u}) (l : i < omega0) :
    gamma alternating i = gamma extended i :=
  sum_agree fun j h => alpha_agree j (h.trans (isLimit_omega0.succ_lt l))

theorem reversed : displayedOmega alternating.{u} < displayedOmega extended := by
  rw [displayedOmega,displayedOmega,count_alternating,count_extended]
  apply join_lt (lt_succ _)
  · intro i l; rw [gamma_agree _ l]
  · intro i l; rw [gamma_agree _ l,beta_agree _ l]
  exact opow_pos _ omega0_pos

theorem nonzero_obstruction :
    alternating.{u} ≠ 0 ∧ extended.{u} ≠ 0 ∧
    omegaMap extended.{u} < omegaMap alternating ∧
    displayedOmega alternating.{u} < displayedOmega extended ∧
    ¬ (omegaMap alternating.{u} = displayedOmega alternating ∧
       omegaMap extended.{u} = displayedOmega extended) := by
  have a : alternating.{u} ≠ 0 := fun h =>
    omega0_pos.ne (length_alternating.symm.trans (length_eq_zero_iff.mpr h)).symm
  have b : extended.{u} ≠ 0 := fun h =>
    (omega0_pos.trans (lt_succ _)).ne (length_extended.symm.trans (length_eq_zero_iff.mpr h)).symm
  have t := om_strict extended_lt.{u}
  refine ⟨a,b,t,reversed,fun h => ?_⟩
  rw [h.1,h.2] at t
  exact reversed.not_le t.le

end Dissertation.Phase2.Signs.OmegaLimit
