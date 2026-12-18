import SurrealAnalysis.Ordinals.P2SignEpsilon
import SurrealAnalysis.Runs.P2SignFixed

/-! Item 2 of the epsilon sign display prescribes counts only at the
indices of the input. The birthday bound forces exhaustion at the limit
of the finite pairs. The second input then reverses the asserted order. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Veblen
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.CutReview (om_strict om_zero)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary BirthdayBound Agrees)

open OmegaLimit Pairs Dissertation.B045.Address
local notation "count" => Dissertation.B045.phi

def EpsilonRuns (x : Surreal.{u}) :=
  ∀ i < count x, alpha (E x) i = eps (gamma x i) ∧
    beta (E x) i = eps (gamma x i) ^ omega0 * beta x i

theorem finite_alpha (n : ℕ) : alpha alternating.{u} n = 1 := by
  rw [alpha,middles alternating_spec,starts alternating_spec,Nat.cast_add,Nat.cast_one,
    Ordinal.add_sub_cancel]

theorem finite_gamma (n : ℕ) : gamma alternating.{u} n = (n : Ordinal.{u})+1 := by
  induction n with
  | zero => rw [gamma,sum_succ,finite_alpha,Nat.cast_zero,sum_zero]
  | succ n ih =>
    rw [gamma,sum_succ,finite_alpha,Nat.cast_succ,Ordinal.add_one_eq_succ (n : Ordinal.{u})]
    rw [gamma] at ih
    rw [ih,← Ordinal.add_one_eq_succ]

theorem exhausted_at_omega (h : EpsilonRuns alternating.{u}) : count (E alternating.{u}) ≤ omega0 := by
  have birthday : length (E alternating.{u}) ≤ eps omega0 := by
    simpa only [length_alternating] using canonical_hierarchy.bound 1 alternating.{u}
  have le : eps omega0 ≤ start (Dissertation.B045.Address.word (E alternating.{u})) omega0 := by
    rw [eps,(phi_normal 1).apply_of_isLimit isLimit_omega0]
    apply Ordinal.iSup_le
    rintro ⟨i,l⟩
    obtain ⟨n,rfl⟩ := lt_omega0.mp l
    have g := (h n (by rw [count_alternating]; exact l)).1
    rw [finite_gamma] at g
    let x := E alternating.{u}
    have p : alpha x n ≤ middle (Dissertation.B045.Address.word x) n := by
      rw [middle_eq]
      exact Ordinal.le_add_left _ _
    exact ((phi_normal 1).monotone (le_succ _)).trans (g.ge.trans
      (p.trans ((mid_le_end _ _).trans (start_mono _ (succ_le_iff.mpr l)))))
  apply le_of_not_gt
  intro q
  rw [Dissertation.B045.phi,← size_eq_count] at q
  exact ((active _).mp q).not_le (birthday.trans le)

theorem epsilon_obstruction :
    ¬ (EpsilonRuns alternating.{u} ∧ EpsilonRuns extended.{u}) := by
  rintro ⟨a,b⟩
  have h := exhausted_at_omega a
  have inside : count (E alternating.{u}) < count extended := by
    rw [count_extended]
    exact lt_succ_iff.mpr h
  have p : 0 < alpha (E extended) (count (E alternating.{u})) := by
    rw [(b _ inside).1]
    exact phi_pos zero_lt_one _
  have l : count (E alternating.{u}) < count (E extended) :=
    lt_of_not_ge (fun q => p.ne' (zero_padding _ q).1)
  have flipped : E alternating.{u} < E extended := by
    rw [← reconstruction (E alternating),← reconstruction (E extended)]
    refine join_lt l ?_ ?_ p
    · intro i t
      have v := t.trans_le h
      rw [(a i (v.trans_eq count_alternating.symm)).1,(b i (t.trans inside)).1,gamma_agree i v]
    intro i t
    have v := t.trans_le h
    rw [(a i (v.trans_eq count_alternating.symm)).2,(b i (t.trans inside)).2,
      gamma_agree i v,beta_agree i v]
  exact flipped.asymm (canonical_hierarchy.strict 1 extended_lt)

theorem higher_fails {a : Ordinal.{u}} (q : Ordinal.{u}) (l : 1 < a) :
    Phi a 0 ≠ Fixed.higher a q 0 ∧ ¬ (∀ x, x ≠ 0 → Phi a x = Fixed.higher a q x) := by
  refine ⟨?_,Fixed.higher_nonzero q l _ (canonical_hierarchy.strict a)⟩
  have e := canonical_hierarchy.agrees a 0
  rw [Dissertation.B049.emb_zero] at e
  rw [e]
  exact (Fixed.higher_zero_disagrees q l).symm

end Dissertation.Phase2.Signs.Veblen
