import SurrealAnalysis.Exponential.P2ExpAddition
import SurrealAnalysis.Exponential.P2ExpMonomials
import SurrealAnalysis.Paths.P2PathRank

/-! Fact 9(3). Strict domination of the logarithm holds after the
initial node. Subsequent terms come from purely infinite exponents. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Truncations Compounds.Exponential Signs.Atomic
open scoped Dissertation.Phase2.Cuesta
variable {x y z : Surreal.{u}}

theorem active_dom {e : Scale.{u}} (h : e ∈ Scale.active x) : Dom e.val x := by
  by_contra ne
  exact Scale.active_iff.mp h ((e.strict.trunc_zero ne).trans
    (e.weak.trunc_zero (e.incl _ ne)).symm)

theorem term_bound (m : y ∈ terms x) : Dom y x := by
  obtain ⟨⟨e,h⟩,rfl⟩ := m
  exact (Scale.size_of_term _ _).trans (active_dom h)

theorem ell_infinite (m : y ∈ terms (ell x)) : ¬ Dom y 1 := by
  obtain ⟨⟨e,h⟩,rfl⟩ := m
  have p : PurelyInfinite (ell x) := by
    obtain ⟨s,r⟩ := Dissertation.B047.onto (ind x)
    rw [ell,← r,scale_value,← native_data.exp_log s,log_exp]
    exact native_data.log_pure s
  have v : unitScale.val < e.val := by rw [unit_val]; exact pure_iff.mp p e h
  intro d
  exact Scale.smaller v ((Scale.term_dom h).trans (by rwa [unit_val]))

theorem large_abs (h : ¬ Dom x 1) : Large |x| := by
  intro n
  rw [low_nat]
  exact lt_of_not_ge fun q => h ⟨n,by simpa using q⟩

theorem log_small (h : ¬ Dom x 1) : ¬ Dom x (logValue |x|) := by
  have p := large_abs h
  have q : Large (logValue |x|) := Concrete.down p 1
  rintro ⟨n,a⟩
  rw [abs_of_pos q.pos] at a
  have b := Concrete.dominates q n
  rw [exp_log onto p.pos] at b
  exact b.not_le a

theorem ell_bound (h : ¬ Dom x 1) : Dom (ell x) (logValue |x|) := by
  have p := large_abs h
  have q : Large (logValue |x|) := Concrete.down p 1
  have nz := abs_pos.mp p.pos
  have pos : 0 < ell x := by
    apply exponential.2.1.lt_iff_lt.mp
    rw [at_zero,ell,exp_log onto (omega_pos _)]
    exact lt_of_not_ge fun t => h ((ind_spec nz).1.trans (posDom (omega_pos _).le t))
  obtain ⟨n,k⟩ := (ind_spec nz).2
  rw [abs_of_pos (omega_pos _)] at k
  have l := p n
  rw [low_nat] at l
  refine ⟨2,?_⟩
  rw [abs_of_pos pos,abs_of_pos q.pos,Nat.cast_ofNat,two_mul]
  apply exponential.2.1.le_iff_le.mp
  rw [ell,exp_log onto (omega_pos _),addition,exp_log onto p.pos]
  exact k.trans (mul_le_mul_of_nonneg_right l.le p.pos.le)

theorem path_growth (P : Branch x) {i : ℕ} (hi : 0 < i) :
    ¬ Dom (P.val (i+1)) 1 ∧ Dom (P.val (i+1)) (logValue |P.val i|) ∧
      ¬ Dom (P.val i) (logValue |P.val i|) := by
  have h : ¬ Dom (P.val i) 1 := by
    cases i with
    | zero => exact (Nat.lt_irrefl _ hi).elim
    | succ i => exact ell_infinite (P.property.2 i)
  exact ⟨ell_infinite (P.property.2 i),
    (term_bound (P.property.2 i)).trans (ell_bound h),log_small h⟩

end Dissertation.Phase2.Paths
