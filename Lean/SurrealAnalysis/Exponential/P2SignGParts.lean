import SurrealAnalysis.Exponential.P2SignGIntervals

/-! Monomials with a nonpositive ordinal exponent. Their dyadic parts
are the simplest points in consecutive unit intervals at the scale. -/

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
open Arithmetic

abbrev negative (a : Ordinal.{u}) : Sides.{u} :=
  ⟨∅,{x | ∃ b < a, x = -ι b}⟩

theorem negative_cut (a : Ordinal.{u}) : Presents (negative a) (-ι a) := by
  refine ⟨⟨fun _ q => False.elim q,?_⟩,?_⟩
  · rintro _ ⟨b,t,rfl⟩
    exact neg_lt_neg (toSurreal.strictMono t)
  intro t p
  rw [length_neg,length_ordinal]
  by_contra! bad
  have z := p.2 _ ⟨length t,bad,rfl⟩
  have h := le_length (-t)
  rw [length_neg] at h
  exact z.not_le (neg_le.mp h)

abbrev scale (a : Ordinal.{u}) := (onto (-ι a)).choose

theorem omega_minimal (p : 0 < x) (t : Dom x (omegaMap (-ι a))) :
    length (omegaMap (-ι a)) ≤ length x := by
  apply (Cuesta.omega_uniform (negative_cut a)).2
  constructor
  · rintro _ (rfl|⟨_,q,_,_⟩)
    · exact p
    exact False.elim q
  rintro _ ⟨z,r,n,rfl⟩
  rw [lt_div_iff₀ (by positivity : (0 : Surreal.{u}) < 2^n)]
  have l := (negative_cut a).1.2 _ r
  apply lt_of_not_ge
  intro bad
  apply scale_order l
  refine Dom.trans ⟨2^n,?_⟩ t
  rw [abs_of_pos (Cuesta.omega_pos _),abs_of_pos p,mul_comm]
  simpa using bad

theorem part_gap (a : Ordinal.{u}) (n : ℕ) : Gap ((scale a).part n) ((scale a).part n) := by
  induction n with
  | zero =>
    rw [Scale.part_zero]
    change Gap (omegaMap (-ι a)) (omegaMap (-ι a))
    intro z w
    rw [abs_lt] at w
    have p : 0 < z := by linarith
    apply omega_minimal p
    refine ⟨2,?_⟩
    rw [abs_of_pos p,abs_of_pos (Cuesta.omega_pos _),Nat.cast_ofNat]
    linarith
  | succ n ih =>
    intro z w
    rw [abs_lt] at w
    have d := (scale a).double_part n
    have p : 0 < z := by linarith
    have r : z < (scale a).part n := by linarith
    let t := min z ((scale a).part n-z)
    have v : 0 < t := lt_min p (sub_pos.mpr r)
    have q : t ≤ z := min_le_left _ _
    have u : t ≤ (scale a).part n - z := min_le_right _ _
    have m : Address.Minimal t ((scale a).part n + (scale a).part n - t) ((scale a).part n) :=
      ⟨q.trans r.le,by linarith,fun y l k => ih y (abs_lt.mpr ⟨by linarith,by linarith⟩)⟩
    exact (bisect v d m (by linarith)).2.2 _ q (by linarith)

theorem part_cut (a : Ordinal.{u}) (n : ℕ) :
    Presents ⟨{0},{(scale a).part n}⟩ ((scale a).part (n+1)) := by
  have p := (scale a).part_pos (n+1)
  have d := (scale a).double_part n
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ rfl
    exact p
  · rintro _ rfl
    linarith
  intro z w
  have l := w.1 _ rfl
  have r := w.2 _ rfl
  exact part_gap _ _ _ (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem unit_cut : Presents ⟨{0},∅⟩ (1 : Surreal.{u}) := by
  refine ⟨⟨?_,fun _ q => False.elim q⟩,?_⟩
  · rintro _ rfl
    exact zero_lt_one
  intro z w
  rw [Facts.length_one]
  exact one_le_iff_pos.mpr (toSurreal.lt_iff_lt.mp
    (by rw [emb_zero]; exact (w.1 _ rfl).trans_le (le_length z)))

theorem base_min {z : Surreal.{u}} (p : 0 < z)
    (r : ∀ n : ℕ, z < Surreal.powHalf n * omegaMap (-ι a+1)) :
    length (omegaMap (-ι a)) ≤ length z := by
  apply (Cuesta.omega_uniform (negative_cut a)).2
  constructor
  · rintro _ (rfl|⟨_,q,_,_⟩)
    · exact p
    exact False.elim q
  rintro _ ⟨_,⟨b,l,rfl⟩,n,rfl⟩
  have s : -ι a + 1 ≤ -ι b := by
    have k := toSurreal.monotone (succ_le_of_lt l)
    rw [emb_succ] at k
    linarith
  rw [lt_div_iff₀ (by positivity : (0 : Surreal.{u}) < 2^n),mul_comm]
  have k := mul_lt_mul_of_pos_left (r n) (by positivity : (0 : Surreal.{u}) < 2^n)
  exact (k.trans_eq ((onto (-ι a+1)).choose.part_bound n)).trans_le
    (Dissertation.CutReview.om_strict.monotone s)

theorem h_base (a : Ordinal.{u}) : h (-ι a+1) = omegaMap (-ι a) := by
  induction a using Ordinal.induction with
  | h a ih =>
    have w := h_uniform (sum_uniform (negative_cut a) unit_cut)
    apply unique_value w
    constructor
    · constructor
      · rintro _ (rfl|⟨_,(⟨_,q,rfl⟩|⟨_,rfl,rfl⟩),rfl⟩)
        · exact Cuesta.omega_pos _
        · exact False.elim q
        simp only [add_zero]
        simpa using (h_canonical (-ι a)).1.2 _ (.inr ⟨0,rfl⟩)
      rintro _ (⟨_,(⟨_,⟨b,q,rfl⟩,rfl⟩|⟨_,q,rfl⟩),rfl⟩|⟨n,rfl⟩)
      · rw [ih _ q]
        exact Dissertation.CutReview.om_strict (neg_lt_neg (toSurreal.strictMono q))
      · exact False.elim q
      have p : (-ι a) < -ι a+1 := lt_add_one _
      exact (index_lt_iff (x := -ι a+1) (Cuesta.omega_pos (-ι a))
        (c := -ι a) ⟨Dom.refl _,Dom.refl _⟩).mp p n
    exact fun z t => base_min (t.1 _ (.inl rfl)) (fun n => t.2 _ (.inr ⟨n,rfl⟩))

end Dissertation.Phase2.Signs.Growth
