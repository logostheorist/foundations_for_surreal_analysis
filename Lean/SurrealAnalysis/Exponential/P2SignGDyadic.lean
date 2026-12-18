import SurrealAnalysis.Exponential.P2SignGParts

/-! Gonshor's dyadic evaluation of g for every nonpositive ordinal
exponent. The n=0 case also gives the reciprocal-index example. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Growth
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview
open Dissertation.Inverse Dissertation.LeaderGraph
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
open Dissertation.B045 Dissertation.B047
open Dissertation.B049 (emb_zero)
open Dissertation.GroundDiagram (ordinal_power left_bound fixed_below)
open Dissertation.GuardComparison (g_bound)
local notation "ι" => Ordinal.toSurreal
variable {x y c : Surreal.{u}} {a b d : Ordinal.{u}}

theorem part_unit (n : ℕ) : (scale (0 : Ordinal.{u})).part n = Surreal.powHalf n := by
  change Surreal.powHalf n * omegaMap (-ι (0 : Ordinal.{u})) = _
  rw [emb_zero,neg_zero,Dissertation.CutReview.om_zero,mul_one]

theorem unit_gap (n : ℕ) : Gap (Surreal.powHalf.{u} n) (Surreal.powHalf n) := by
  simpa only [part_unit] using (part_gap (0 : Ordinal.{u}) n)

theorem half_positive (n : ℕ) : 0 < Surreal.powHalf.{u} n := by
  rw [← part_unit]
  exact Scale.part_pos _ _

theorem half_le (n : ℕ) : Surreal.powHalf.{u} n ≤ 1 := by
  induction n with
  | zero => rw [Surreal.powHalf_zero]
  | succ n ih =>
    have d := Surreal.double_powHalf_succ_eq_powHalf.{u} n
    linarith only [ih,d,half_positive.{u} (n+1)]

theorem negative_gap (a : Ordinal.{u}) : Gap 1 (-ι a) := by
  apply Gap.neg
  intro t p
  rw [length_ordinal]
  by_contra! bad
  have k := toSurreal.monotone (succ_le_of_lt bad)
  rw [emb_succ] at k
  have q := le_length t
  rw [abs_lt] at p
  linarith only [p,q,k]

theorem g_part (a : Ordinal.{u}) (n : ℕ) :
    g ((scale a).part n) = -ι a + Surreal.powHalf n := by
  induction n with
  | zero =>
    rw [Scale.part_zero,Surreal.powHalf_zero]
    change g (omegaMap (-ι a)) = _
    rw [← h_base,left_inv]
  | succ n ih =>
    have w := g_uniform ((scale a).part_pos (n+1))
      (c := -ι a) ⟨(scale a).small_part _,(scale a).part_dom _⟩ (part_cut a n)
    have d := Surreal.double_powHalf_succ_eq_powHalf.{u} n
    have p := half_positive.{u} (n+1)
    apply unique_value w
    constructor
    · constructor
      · rintro z (r|⟨_,rfl,t,rfl⟩)
        · rw [Set.mem_singleton_iff.mp r]
          exact lt_add_of_pos_right _ p
        exact False.elim (lt_irrefl _ t)
      · rintro _ ⟨_,rfl,rfl⟩
        rw [ih]
        linarith only [d,p]
    intro z j
    have l := j.1 _ (.inl rfl)
    have r := j.2 _ ⟨_,rfl,rfl⟩
    rw [ih] at r
    exact ((Gap.mono (negative_gap a) (half_le (n+1))).add (unit_gap _)) _
      (abs_lt.mpr ⟨by linarith only [l],by linarith only [d,r]⟩)

theorem half_eq (n : ℕ) : Surreal.powHalf.{u} n = 1/2^n := by
  have t := (scale (0 : Ordinal.{u})).part_bound n
  rw [part_unit] at t
  change (2 : Surreal.{u})^n * Surreal.powHalf n = omegaMap (-ι 0) at t
  rw [emb_zero,neg_zero,Dissertation.CutReview.om_zero,mul_comm] at t
  exact (eq_div_iff (by positivity : (2 : Surreal.{u})^n ≠ 0)).mpr t

theorem dyadic (a : Ordinal.{u}) (n : ℕ) :
    g (1/2^n * omegaMap (-ι a)) = -ι a + 1/2^n := by
  rw [← half_eq]
  exact g_part a n

theorem dyadic_fixed (n : ℕ) : g (1/2^n : Surreal.{u}) = 1/2^n := by
  simpa only [emb_zero,neg_zero,Dissertation.CutReview.om_zero,mul_one,zero_add]
    using dyadic (0 : Ordinal.{u}) n

theorem reciprocal : g (omegaMap (-1 : Surreal.{u})) = 0 := by
  have t := dyadic (1 : Ordinal.{u}) 0
  norm_num [emb_unit] at t
  exact t

theorem exp_reciprocal {F : Unary.{u}} (p : Dissertation.ExpDiagram.Relation F g) :
    F (omegaMap (omegaMap (-1))) = omegaMap 1 := by
  rw [p _ (Cuesta.omega_pos _),reciprocal,Dissertation.CutReview.om_zero]

end Dissertation.Phase2.Signs.Growth
