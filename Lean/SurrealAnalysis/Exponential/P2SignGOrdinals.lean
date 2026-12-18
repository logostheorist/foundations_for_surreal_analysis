import SurrealAnalysis.Exponential.P2SignHG

/-! Exact ordinal values of g and the lower bound for every x ≥ 1. -/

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

theorem positive_emb (p : 0 < a) : 0 < ι a := by
  rw [← emb_zero]
  exact toSurreal.strictMono p

theorem g_one : g (1 : Surreal.{u}) = 1 := by
  rw [← emb_unit]
  exact fixed_below g_ordinal zero_lt_one (one_lt_phi zero_lt_one _)

theorem g_lower (q : 1 ≤ x) : x ≤ g x := by
  induction x using (InvImage.wf length wellFounded_lt).induction with
  | h x ih =>
    have p := zero_lt_one.trans_le q
    have t : 1 ≤ g x := g_one.ge.trans (g_mono zero_lt_one q)
    obtain ⟨c,_,w⟩ := g_canonical x p
    by_contra! k
    have s : Between (canonical x) (g x) := by
      constructor
      · intro y l
        rcases lt_or_ge y 1 with e|e
        · exact e.trans_le t
        exact (ih y (prior_shorter l.1) e).trans_lt
          (w.1.1 _ (.inr ⟨y,l,zero_lt_one.trans_le e,rfl⟩))
      exact fun y r => k.trans r.2
    have m : Between (gOptions (canonical x) c) x := by
      refine ⟨fun _ l => (w.1.1 _ l).trans k,?_⟩
      rintro _ ⟨y,l,rfl⟩
      exact l.2.trans_le (ih y (prior_shorter l.1) (q.trans l.2.le))
    exact k.ne (unique_value ⟨s,fun y hy => (w.2 x m).trans ((canonical_presents x).2 y hy)⟩
      (canonical_presents x))

theorem g_ordinal_value (p : 0 < a) : g (ι a) = ι (length (g (ι a))) := by
  obtain ⟨c,_,w⟩ := g_ordinal a (positive_emb p)
  let t := ι (length (g (ι a)))
  have s : Between
      ⟨{c} ∪ {z | ∃ b : Ordinal.{u}, 0 < ι b ∧ b < a ∧ z = g (ι b)},∅⟩ t :=
    ⟨fun _ l => (w.1.1 _ l).trans_le (le_length _),fun _ l => False.elim l⟩
  exact unique_value w ⟨s,fun z hz => (length_ordinal _).trans_le (w.2 z hz)⟩

theorem eps_iff (a : Ordinal.{u}) : omega0 ^ a = a ↔ ∃ d, eps d = a := by
  change _ ↔ a ∈ Set.range (phi 1)
  rw [phi_eq_enumeration one_ne_zero,range_enumOrd (not_bddAbove_fp_bfamily.{u,u} (fun b _ => phi_normal b))]
  simp only [Set.mem_iInter,Function.mem_fixedPoints_iff]
  constructor
  · intro p b r
    rw [lt_one_iff_zero.mp r,Dissertation.B060.phi_zero]
    exact p
  exact fun p => by simpa using p 0 zero_lt_one

theorem ordinal_index (l : Leader (ι a) c) (e : omega0 ^ a ≠ a) : c < ι a := by
  have high : a < omega0 ^ a := ((isNormal_opow one_lt_omega0).strictMono.le_apply).lt_of_ne e.symm
  have bound := (le_length (omegaMap c)).trans (toSurreal.monotone (leader_bound l).2)
  rw [length_ordinal] at bound
  apply Dissertation.CutReview.om_strict.lt_iff_lt.mp
  rw [ordinal_power]
  exact bound.trans_lt (toSurreal.strictMono high)

theorem successor_value (p : 0 < a) (r : ι a < g (ι a)) : g (ι a) = ι a + 1 := by
  refine le_antisymm (g_bound g_ordinal _ (positive_emb p)) ?_
  rw [← emb_succ,g_ordinal_value p]
  rw [g_ordinal_value p] at r
  exact toSurreal.monotone (succ_le_of_lt (toSurreal.lt_iff_lt.mp r))

theorem eps_shift (d : Ordinal.{u}) (n : ℕ) : g (ι (eps d + n)) = ι (eps d + n) + 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    have p : 0 < eps d := phi_pos zero_lt_one d
    apply successor_value p
    apply left_bound g_canonical (positive_emb p)
    rw [Leader,ordinal_power,eps_omega_fixed]
    exact ⟨Dom.refl _,Dom.refl _⟩
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ]
    rw [← emb_succ] at ih
    apply successor_value (Ordinal.succ_pos _)
    exact ih.symm.trans_lt (g_strict
      (positive_emb ((phi_pos zero_lt_one d).trans_le (Ordinal.le_add_right _ _)))
      (toSurreal.strictMono (lt_succ _)))

def Window (a : Ordinal.{u}) := ∃ d, eps d ≤ a ∧ a < eps d + omega0

theorem window_iff : Window a ↔ ∃ d, ∃ n : ℕ, eps d + n = a := by
  constructor
  · rintro ⟨d,q,t⟩
    have e := Ordinal.add_sub_cancel_of_le q
    have m : a - eps d < omega0 := by
      by_contra! bad
      exact t.not_le ((add_le_add_left bad _).trans_eq e)
    obtain ⟨n,h⟩ := lt_omega0.mp m
    exact ⟨d,n,by rw [← h]; exact e⟩
  rintro ⟨d,n,rfl⟩
  exact ⟨d,Ordinal.le_add_right _ _,add_lt_add_left (nat_lt_omega0 _) _⟩

theorem no_shift (p : 0 < a) (m : ¬ Window a) : g (ι a) = ι a := by
  induction a using Ordinal.induction with
  | h a ih =>
    have q := positive_emb p
    have ge : 1 ≤ ι a := by
      rw [← emb_unit]
      exact toSurreal.monotone (one_le_iff_pos.mpr p)
    obtain ⟨c,l,w⟩ := g_ordinal a q
    refine le_antisymm ((le_length _).trans (toSurreal.monotone (w.2 (ι a) ?_ |>.trans_eq
      (length_ordinal a)))) (g_lower ge)
    refine ⟨?_,fun _ k => False.elim k⟩
    rintro z (r|⟨b,k,j,rfl⟩)
    · refine (Set.mem_singleton_iff.mp r).trans_lt (ordinal_index l ?_)
      intro e
      obtain ⟨d,hd⟩ := (eps_iff _).mp e
      exact m (window_iff.mpr ⟨d,0,by simp [hd]⟩)
    have z := g_bound g_ordinal _ k
    rw [← emb_succ] at z
    rcases (succ_le_of_lt j).eq_or_lt with e|e
    · have v : ¬ Window b := by
        intro u
        obtain ⟨d,n,rfl⟩ := window_iff.mp u
        exact m (window_iff.mpr ⟨d,n+1,by rw [Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ,e]⟩)
      rw [ih _ j (toSurreal.lt_iff_lt.mp (by rwa [emb_zero])) v]
      exact toSurreal.strictMono j
    exact z.trans_lt (toSurreal.strictMono e)

theorem ordinal_result (p : 0 < a) :
    (Window a → g (ι a) = ι a + 1) ∧ (¬ Window a → g (ι a) = ι a) := by
  refine ⟨?_,no_shift p⟩
  intro k
  obtain ⟨d,n,rfl⟩ := window_iff.mp k
  exact eps_shift d n

end Dissertation.Phase2.Signs.Growth
