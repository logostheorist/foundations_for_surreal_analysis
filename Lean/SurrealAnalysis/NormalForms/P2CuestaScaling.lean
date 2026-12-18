import SurrealAnalysis.NormalForms.P2CuestaGrid
import SurrealAnalysis.Runs.P2SignReal

/-! §2.3, Fact 1. Real coefficients and their dyadic option prefixes. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B025 Dissertation.SurdReview Dissertation.CutReview
open Dissertation.Phase2.Signs.Facts
open Dissertation.B060 (length)
variable {x y z t p : Surreal.{u}} {a b r : ℝ}

theorem real_option (h : Prior x (real r)) : ∃ a : ℝ, dyadic a ∧ x = real a :=
  (finite_iff_dyadic x).mp ((prior_shorter h).trans_le (real_length _))

/-- Item (6), and item (2) for a real upper coefficient. -/
theorem scale_prior (y : Surreal.{u}) (h : Prior x (real r)) :
    Prior (omegaMap y * x) (omegaMap y * real r) := by
  obtain ⟨a,⟨n,k,w⟩,rfl⟩ := real_option h
  obtain ⟨d,rfl⟩ := onto y
  rw [scale_value]
  exact ⟨scaled_dyadic d w h.1,fun g => h.2 (mul_left_cancel₀ d.pos.ne' g)⟩

theorem scale_left (y : Surreal.{u}) (h : x ∈ (canonical (real r)).L) :
    Prior (omegaMap y * x) (omegaMap y * real r) := scale_prior _ h.1

theorem scale_right (y : Surreal.{u}) (h : x ∈ (canonical (real r)).R) :
    Prior (omegaMap y * x) (omegaMap y * real r) := scale_prior _ h.1

/-- Addition preserves simplicity along two compatible positive displacements. -/
theorem shift_prefix (l : x ≤ y) (h : Extends x y)
    (p : 0 ≤ t) (q : t < y-x) (v : Extends t (y-x)) :
    Prior (x+t) y := by
  have b : x+t < y := by linarith
  obtain ⟨z,a,u,w⟩ := separator b.le
  have eq : x+t = z := by
    rcases a.eq_or_lt with g|g
    · exact g
    rcases above_add g ⟨a,le_rfl,fun _ i j => w _ i (j.trans u)⟩ with
      ⟨c,lt,r,k⟩|⟨c,lt,r,k⟩
    · exact (lt.not_le ((min_left h l).2.2 c r.le (by linarith))).elim
    · exact (lt.not_le ((min_left v q.le).2.2 c r.le (by linarith))).elim
  exact ⟨min_prefix (.inl ⟨le_rfl,b.le,fun _ i j => (congrArg length eq).le.trans (w _ i j)⟩),b.ne⟩

theorem scaled_displacement (h : z ∈ (canonical y).L) (l : 0 < a) (n : ℕ) :
    omegaMap z * n < omegaMap y * real a ∧
    Extends (omegaMap z * n) (omegaMap y * real a) := by
  obtain ⟨e,rfl⟩ := onto y
  obtain ⟨d,rfl⟩ := onto z
  have hp := (om_prior h.1).1
  rw [scale_value,scale_value] at hp ⊢
  rw [mul_comm d.val]
  have f := scaled_pos e l
  have g := scaled_dom e l.ne'
  have k : Dom (e.val * real a) e.val := by rw [← pure_eq]; exact pure_dom _ _
  have m := Scale.smaller (power_lt.mp h.2)
  have b : ¬ Dom (e.val * real a) d.val := fun u => m (g.trans u)
  refine ⟨?_,Scale.nat_prefix (chain_prefix hp (e.simplest f k g)) f b n⟩
  exact lt_of_not_ge fun v => b ⟨n,by rw [abs_of_pos f,abs_of_pos d.pos]; exact v⟩

/-- Item (8) for every actual left option. -/
theorem left_perturbation (h : z ∈ (canonical y).L)
    (k : x ∈ (canonical (real r)).L) (n : ℕ) :
    Prior (omegaMap y * x + omegaMap z * n) (omegaMap y * real r) := by
  obtain ⟨a,_,rfl⟩ := real_option k.1
  have d := scaled_displacement h (sub_pos.mpr (real_strict.lt_iff_lt.mp k.2)) n
  rw [map_sub,mul_sub] at d
  exact shift_prefix (mul_le_mul_of_nonneg_left k.2.le (omega_pos _).le)
    (scale_left _ k).1 (mul_nonneg (omega_pos _).le (Nat.cast_nonneg _)) d.1 d.2

/-- Item (9), reading the order sign as strict simplicity. -/
theorem right_perturbation (h : z ∈ (canonical y).L)
    (k : x ∈ (canonical (real r)).R) (n : ℕ) :
    Prior (omegaMap y * x - omegaMap z * n) (omegaMap y * real r) := by
  have v : -x ∈ (canonical (real (-r))).L := by
    rw [map_neg]
    exact ⟨⟨reverse_prefix k.1.1,mt neg_inj.mp k.1.2⟩,neg_lt_neg k.2⟩
  have d := left_perturbation h v n
  have p : Prior (-(omegaMap y * -x + omegaMap z * n)) (-(omegaMap y * real (-r))) :=
    ⟨reverse_prefix d.1,mt neg_inj.mp d.2⟩
  rwa [map_neg,mul_neg,mul_neg,neg_neg,neg_add,neg_neg,← sub_eq_add_neg] at p

end Dissertation.Phase2.Cuesta
