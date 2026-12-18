import SurrealAnalysis.Exponential.P2SignGOrdinals
import SurrealAnalysis.Runs.P2SignReal

/-! The ordinal cap is essential. Within a window-free interval of
ordinals, the initial plus count controls the leading exponent of all
inputs and the canonical recursion fixes every point. -/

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

def Clear (a b : Ordinal.{u}) := ∀ d, a ≤ d → d ≤ b → ¬ Window d

theorem clear_opow (k : Clear a b) (l : a ≤ d) (r : d ≤ b) : d < omega0 ^ d := by
  refine (isNormal_opow one_lt_omega0).strictMono.le_apply.lt_of_ne ?_
  intro e
  obtain ⟨v,t⟩ := (eps_iff d).mp e.symm
  exact k d l r (window_iff.mpr ⟨v,0,by simp [t]⟩)

theorem index_below (l : ι a ≤ x) (r : x ≤ ι b) (k : Clear a b)
    (q : Leader x c) : c < x := by
  let m := Dissertation.B049.alpha x
  have t : x ≤ ι m := Dissertation.B049.major x
  have u : m ≤ b := Dissertation.B049.least r
  have v := toSurreal.le_iff_le.mp (l.trans t)
  rcases v.eq_or_lt with e|e
  · have w := (le_antisymm l (t.trans_eq (congrArg ι e.symm))).symm
    rw [w] at q ⊢
    exact ordinal_index q (clear_opow k le_rfl (e.le.trans u)).ne'
  have z : ∃ d < m, m ≤ omega0 ^ d := by
    rcases zero_or_succ_or_limit m with f|⟨d,f⟩|f
    · exact False.elim ((e.trans_eq f).not_le (Ordinal.zero_le _))
    · have s := lt_succ d
      have high := clear_opow k (le_of_lt_succ (e.trans_eq f)) ((s.trans_eq f.symm).le.trans u)
      exact ⟨d,s.trans_eq f.symm,f.trans_le (succ_le_of_lt high)⟩
    obtain ⟨d,s,j⟩ := (lt_opow_of_limit omega0_pos.ne' f).mp (clear_opow k e.le u)
    exact ⟨d,s,j.le⟩
  obtain ⟨d,s,j⟩ := z
  have y : ι d < x := lt_of_not_ge fun p => s.not_le (Dissertation.B049.least p)
  have high := t.trans (toSurreal.monotone j)
  rw [← ordinal_power] at high
  exact lt_of_not_ge fun low => scale_order (y.trans_le low)
    (q.2.trans (posDom (l.trans' (Dissertation.B049.nonneg _)) high))

theorem interval (p : 0 < a) (l : ι a ≤ x) (r : x ≤ ι b) (k : Clear a b) :
    g x = x := by
  have m := toSurreal.le_iff_le.mp (l.trans r)
  have lower := no_shift p (k _ le_rfl m)
  have upper := no_shift (p.trans_le m) (k _ m le_rfl)
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    have v := (positive_emb p).trans_le l
    have high := (g_mono v r).trans_eq upper
    have low := lower.ge.trans (g_mono (positive_emb p) l)
    obtain ⟨c,t,w⟩ := g_canonical x v
    have u : Between (canonical x) (g x) := by
      constructor
      · intro y hy
        rcases lt_or_ge y (ι a) with z|z
        · exact z.trans_le low
        exact w.1.1 _ (.inr ⟨y,hy,(positive_emb p).trans_le z,
          (ih y (prior_shorter hy.1) z (hy.2.le.trans r)).symm⟩)
      intro y hy
      rcases lt_or_ge (ι b) y with z|z
      · exact high.trans_lt z
      exact w.1.2 _ ⟨y,hy,(ih y (prior_shorter hy.1) (l.trans hy.2.le) z).symm⟩
    apply unique_value (A := canonical x) _ (canonical_presents x)
    refine ⟨u,fun _ e => (w.2 x ?_).trans ((canonical_presents x).2 _ e)⟩
    constructor
    · rintro z (f|⟨y,hy,py,rfl⟩)
      · exact (Set.mem_singleton_iff.mp f).trans_lt (index_below l r k t)
      rcases lt_or_ge y (ι a) with z|z
      · exact (g_strict py z).trans_le (lower.le.trans l)
      rw [ih y (prior_shorter hy.1) z (hy.2.le.trans r)]
      exact hy.2
    rintro _ ⟨y,hy,rfl⟩
    rcases lt_or_ge (ι b) y with z|z
    · exact (r.trans upper.ge).trans_lt (g_strict (v.trans_le r) z)
    rw [ih y (prior_shorter hy.1) (l.trans hy.2.le) z]
    exact hy.2

theorem initial_interval (l : 1 ≤ x) (r : x ≤ ι b) (k : b < eps 0) : g x = x := by
  rw [← emb_unit] at l
  apply interval zero_lt_one l r
  rintro c _ s ⟨d,t,_⟩
  exact k.not_le (((phi_normal 1).monotone (Ordinal.zero_le d)).trans (t.trans s))

theorem later_interval (l : ι (eps d + omega0) ≤ x) (r : x ≤ ι b)
    (k : b < eps (d+1)) : g x = x := by
  apply interval (lt_of_lt_of_le (phi_pos zero_lt_one d) (Ordinal.le_add_right _ _)) l r
  rintro c q s ⟨e,t,u⟩
  have j : e < d+1 := (phi_normal 1).strictMono.lt_iff_lt.mp ((t.trans s).trans_lt k)
  have w := (phi_normal 1).monotone (le_of_lt_succ j)
  exact u.not_le ((add_le_add_right w _).trans q)

theorem natural (n : ℕ) (p : 0 < n) : g (n : Surreal.{u}) = n := by
  have m : (n : Ordinal.{u}) < eps 0 :=
    (nat_lt_omega0 n).trans
      (by rw [← opow_one omega0]
          exact ((isNormal_opow one_lt_omega0).strictMono (one_lt_phi zero_lt_one _)).trans_eq
            (eps_omega_fixed 0))
  rw [← Facts.nat_emb]
  exact fixed_below g_ordinal (by exact_mod_cast p) m

end Dissertation.Phase2.Signs.Growth
