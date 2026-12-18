import SurrealAnalysis.NormalForms.P2CuestaScaling
import SurrealAnalysis.Ordinals.P2CuestaOmega

/-! §2.3. Two-sided real options and the nondyadic coefficient formula. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B045.Address Dissertation.B047
open Dissertation.B025 Dissertation.SurdReview Dissertation.CutReview
open Dissertation.Phase2.Signs.Facts Dissertation.Phase2.NormalForm
open Dissertation.B060 (length length_ordinal)
variable {x y z t : Surreal.{u}} {a b r s : ℝ}

theorem nat_predecessor {n : ℕ} (h : Extends x (real n)) : ∃ k : ℕ, x = real k := by
  have l : length x ≤ length (real.{u} n) := h.1
  have day (k : ℕ) : length (real.{u} k) = k := by rw [map_natCast,← nat_emb,length_ordinal]
  rw [day] at l
  obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp (l.trans_lt (Ordinal.nat_lt_omega0 n))
  rw [hk] at l
  have p := nat_scale_prefix unitScale.{u} k n (Nat.cast_le.mp l)
  rw [unit_val,one_mul,one_mul] at p
  exact ⟨k,prefix_unique h p (hk.trans (day _).symm)⟩

theorem two_sides (hr : ¬ ∃ k : ℤ, r = k) :
    (canonical (real.{u} r)).L.Nonempty ∧ (canonical (real.{u} r)).R.Nonempty := by
  have right (s : ℝ) (hs : ¬ ∃ k : ℤ, s = k) : (canonical (real.{u} s)).R.Nonempty := by
    obtain ⟨n,hn⟩ := exists_nat_gt s
    by_contra bad
    have t : Extends (real.{u} s) (real n) := canonical_interval.mp
      ⟨fun _ h => h.2.trans (real_strict hn),fun u h => False.elim (bad ⟨u,h⟩)⟩
    obtain ⟨k,g⟩ := nat_predecessor t
    exact hs ⟨k,by rw [Int.cast_natCast]; exact real_strict.injective g⟩
  refine ⟨?_,right _ hr⟩
  have h : ¬ ∃ k : ℤ, -r = k := by
    rintro ⟨k,h⟩
    exact hr ⟨-k,by rw [Int.cast_neg,← h,neg_neg]⟩
  obtain ⟨t,g⟩ := right (-r) h
  rw [map_neg] at g
  exact ⟨-t,⟨by simpa only [neg_neg] using reverse_prefix g.1.1,
    (neg_lt.mp g.2).ne⟩,neg_lt.mp g.2⟩

theorem dense_options (h : ¬ dyadic r) :
    (∀ a < r, ∃ t ∈ (canonical (real.{u} r)).L, real a < t) ∧
    (∀ b > r, ∃ t ∈ (canonical (real.{u} r)).R, t < real b) := by
  have bad (s : ℝ) (ne : r ≠ s) (g : Extends (real.{u} r) (real s)) : False := by
    have l := prior_shorter (show Prior (real.{u} r) (real s) from ⟨g,fun j => ne (real_strict.injective j)⟩)
    rw [(real_nondyadic _).mpr h] at l
    exact l.not_le (real_length _)
  constructor
  · intro a l
    obtain ⟨c,v,w⟩ := exists_between l
    by_contra! g
    exact bad c w.ne' (canonical_interval.mp
      ⟨fun t ht => (g _ ht).trans_lt (real_strict v),fun t ht => (real_strict w).trans ht.2⟩)
  · intro b l
    obtain ⟨c,v,w⟩ := exists_between l
    by_contra! g
    exact bad c v.ne (canonical_interval.mp
      ⟨fun t ht => ht.2.trans (real_strict v),fun t ht => (real_strict w).trans_le (g _ ht)⟩)

def scaledOptions (y : Surreal.{u}) (r : ℝ) : Sides.{u} :=
  ⟨(omegaMap y * ·) '' (canonical (real r)).L,(omegaMap y * ·) '' (canonical (real r)).R⟩

theorem scaled_between (y : Surreal.{u}) (r : ℝ) :
    Between (scaledOptions y r) (omegaMap y * real r) := by
  constructor
  · rintro _ ⟨x,h,rfl⟩
    exact mul_lt_mul_of_pos_left h.2 (omega_pos _)
  · rintro _ ⟨x,h,rfl⟩
    exact mul_lt_mul_of_pos_left h.2 (omega_pos _)

theorem real_coefficient (d : Scale.{u}) (r : ℝ) : d.coordinate (d.val * real r) = r := by
  rw [← pure_eq]
  exact (pure_coeff d r d).trans (if_pos rfl)

theorem real_scaled_dom (d : Scale.{u}) (r : ℝ) : Dom (d.val * real r) d.val := by
  rw [← pure_eq]
  exact pure_dom d r

theorem nondyadic_cut (y : Surreal.{u}) (h : ¬dyadic r) :
    Presents (scaledOptions y r) (omegaMap y * real r) := by
  refine ehrlich.mpr ⟨scaled_between _ _,fun t g => ?_⟩
  obtain ⟨e,rfl⟩ := onto y
  have left (a : ℝ) (l : a < r) : e.val * real a < t := by
    obtain ⟨z,hz,u⟩ := (dense_options.{u} h).1 a l
    have v := g.1 _ ⟨z,hz,rfl⟩
    change omegaMap (power e) * z < t at v
    rw [scale_value] at v
    exact (mul_lt_mul_of_pos_left u e.pos).trans v
  have right (b : ℝ) (l : r < b) : t < e.val * real b := by
    obtain ⟨z,hz,u⟩ := (dense_options.{u} h).2 b l
    have v := g.2 _ ⟨z,hz,rfl⟩
    change t < omegaMap (power e) * z at v
    rw [scale_value] at v
    exact v.trans (mul_lt_mul_of_pos_left u e.pos)
  have dt : Dom t e.val := by
    rcases le_total 0 t with p|p
    · exact (posDom p (right _ (lt_add_one r)).le).trans (real_scaled_dom _ _)
    · apply Dom.trans _ (real_scaled_dom e (r-1))
      have f := left _ (sub_lt_self r zero_lt_one)
      exact Dom.of_le (by rw [abs_of_nonpos p,abs_of_nonpos (f.le.trans p)]; exact neg_le_neg f.le)
  have eq : e.coordinate t = r := by
    rcases lt_trichotomy (e.coordinate t) r with l|l|l
    · obtain ⟨a,p,q⟩ := exists_between l
      have m := coord_mono (real_scaled_dom e a) dt (left a q).le
      rw [real_coefficient] at m
      exact (p.not_le m).elim
    · exact l
    · obtain ⟨b,p,q⟩ := exists_between l
      have m := coord_mono dt (real_scaled_dom e b) (right b p).le
      rw [real_coefficient] at m
      exact (q.not_le m).elim
  have v := term_eq t e
  rw [Scale.term,e.weak.trunc_zero dt,sub_zero,show Scale.coeff t e = r from eq] at v
  rw [scale_value,← v]
  exact e.strict.trunc_prefix _

end Dissertation.Phase2.Cuesta
