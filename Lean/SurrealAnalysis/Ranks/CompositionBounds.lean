import SurrealAnalysis.Ranks.VeblenRank

/-!
# General composition bounds for the dissertation's Veblen rank

This extends the checked B060 counterexample. It proves a maximum-plus-one
bound from the rank definition, and a single uniform bound for arbitrarily
long finite words in functions with bounded ranks. No composition bound is
assumed as an axiom.
-/

noncomputable section

universe u

namespace Dissertation.B060

open Ordinal SetTheory

theorem phi_index_mono (x : Ordinal.{u}) : Monotone (fun a => phi a x) := by
  intro a b hab
  rcases lt_or_eq_of_le hab with h | rfl
  · calc
      phi a x ≤ phi a (phi b x) := (phi_normal a).monotone (phi_normal b).le_apply
      _ = phi b x := phi_fixed h x
  · rfl

theorem leading_mono : Monotone (leading : Ordinal.{u} → Ordinal.{u}) := by
  intro a b hab
  by_cases ha : a = 0
  · simp only [leading, if_pos ha]
    exact Ordinal.zero_le _
  · have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) (Ordinal.zero_le a))
    simp only [leading, if_neg ha, if_neg hb]
    exact (isNormal_opow one_lt_omega0).monotone (log_mono_right omega0 hab)

theorem leading_le_self (a : Ordinal.{u}) : leading a ≤ a := by
  by_cases ha : a = 0
  · simp [leading, ha]
  · simpa only [leading, if_neg ha] using opow_log_le_self omega0 ha

theorem rho_le_length (x : Surreal.{u}) : rho x ≤ length x := leading_le_self _

/-- A strict leading-monomial cutoff is also a strict length cutoff when
the cutoff is an omega fixed point. -/
theorem length_lt_of_rho_lt {x : Surreal.{u}} {T : Ordinal.{u}}
    (hT : omega0 ^ T = T) (hx : rho x < T) : length x < T := by
  by_contra hn
  have h := leading_mono (le_of_not_gt hn)
  rw [leading_fixed hT] at h
  exact (not_lt_of_ge h) hx

theorem eps_omega_fixed (gamma : Ordinal.{u}) : omega0 ^ eps gamma = eps gamma := by
  simpa only [phi_zero] using phi_fixed (a := 1) (b := 0) zero_lt_one gamma

theorem partialBound_mono {f : Surreal.{u} → Surreal.{u}} {gamma a b : Ordinal.{u}}
    (h : PartialBound f gamma a) (hab : a ≤ b) : PartialBound f gamma b := by
  intro x hx
  exact (h x hx).trans_le (phi_index_mono gamma (add_le_add_right hab 1))

theorem bound_mono {f : Surreal.{u} → Surreal.{u}} {a b : Ordinal.{u}}
    (h : Bound f a) (hab : a ≤ b) : Bound f b :=
  fun gamma => partialBound_mono (h gamma) hab

theorem partialBound_of_pvr_le {f : Surreal.{u} → Surreal.{u}} {gamma a : Ordinal.{u}}
    (h : PVR f gamma ≤ ↑a) : PartialBound f gamma a := by
  classical
  by_cases hn : ∃ b, PartialBound f gamma b
  · have hmin : PartialBound f gamma (sInf {b | PartialBound f gamma b}) :=
      csInf_mem hn
    have hle : sInf {b | PartialBound f gamma b} ≤ a := by
      simpa only [PVR, rankOfBounds, if_pos hn, WithTop.coe_le_coe] using h
    exact partialBound_mono hmin hle
  · simp only [PVR, rankOfBounds, if_neg hn, WithTop.top_le_iff, WithTop.coe_ne_top] at h

theorem bound_of_vr_le {f : Surreal.{u} → Surreal.{u}} {a : Ordinal.{u}}
    (h : VR f ≤ ↑a) : Bound f a := by
  intro gamma
  exact partialBound_of_pvr_le ((le_iSup (fun delta => PVR f delta) gamma).trans h)

theorem vr_le_iff_bound (f : Surreal.{u} → Surreal.{u}) (a : Ordinal.{u}) :
    VR f ≤ ↑a ↔ Bound f a := ⟨bound_of_vr_le, vr_le_of_bound⟩

def Preserves (f : Surreal.{u} → Surreal.{u}) (T : Ordinal.{u}) : Prop :=
  ∀ x, length x < T → length (f x) < T

theorem preserves_comp {f g : Surreal.{u} → Surreal.{u}} {T : Ordinal.{u}}
    (hf : Preserves f T) (hg : Preserves g T) : Preserves (f ∘ g) T :=
  fun x hx => hf (g x) (hg x hx)

theorem bound_preserves_fixed {f : Surreal.{u} → Surreal.{u}} {a T : Ordinal.{u}}
    (hf : Bound f a) (heps : eps T = T) (hlevel : phi (a + 1) T = T)
    (homega : omega0 ^ T = T) : Preserves f T := by
  intro x hx
  apply length_lt_of_rho_lt homega
  have h := hf T x (by simpa only [heps] using hx)
  simpa only [hlevel] using h

/-- This is phi_(M+2)(gamma), written as two successors to expose the
fixed-point indices in the proofs. -/
def commonCutoff (M gamma : Ordinal.{u}) : Ordinal.{u} := phi ((M + 1) + 1) gamma

theorem one_lt_cutoff_index (M : Ordinal.{u}) : 1 < (M + 1) + 1 := by
  have h : (1 : Ordinal.{u}) ≤ M + 1 := by
    simpa only [zero_add] using add_le_add_right (Ordinal.zero_le M) 1
  exact h.trans_lt (Order.lt_succ (M + 1))

theorem commonCutoff_eps_fixed (M gamma : Ordinal.{u}) :
    eps (commonCutoff M gamma) = commonCutoff M gamma :=
  phi_fixed (one_lt_cutoff_index M) gamma

theorem commonCutoff_level_fixed (M gamma : Ordinal.{u}) :
    phi (M + 1) (commonCutoff M gamma) = commonCutoff M gamma :=
  phi_fixed (Order.lt_succ (M + 1)) gamma

theorem commonCutoff_omega_fixed (M gamma : Ordinal.{u}) :
    omega0 ^ commonCutoff M gamma = commonCutoff M gamma := by
  simpa only [phi_zero] using phi_fixed
    (a := (M + 1) + 1) (b := 0) (zero_lt_one.trans (one_lt_cutoff_index M)) gamma

theorem eps_le_commonCutoff (M gamma : Ordinal.{u}) : eps gamma ≤ commonCutoff M gamma :=
  phi_index_mono gamma (one_lt_cutoff_index M).le

theorem commonCutoff_preserved {f : Surreal.{u} → Surreal.{u}} {M : Ordinal.{u}}
    (hf : Bound f M) (gamma : Ordinal.{u}) : Preserves f (commonCutoff M gamma) :=
  bound_preserves_fixed hf (commonCutoff_eps_fixed M gamma)
    (commonCutoff_level_fixed M gamma) (commonCutoff_omega_fixed M gamma)

theorem bound_comp_max_add_one {f g : Surreal.{u} → Surreal.{u}} {a b : Ordinal.{u}}
    (hf : Bound f a) (hg : Bound g b) : Bound (f ∘ g) (max a b + 1) := by
  let M := max a b
  have hfM : Bound f M := bound_mono hf (le_max_left a b)
  have hgM : Bound g M := bound_mono hg (le_max_right a b)
  intro gamma x hx
  have hlen : length x < commonCutoff M gamma := hx.trans_le (eps_le_commonCutoff M gamma)
  have hpres := preserves_comp (commonCutoff_preserved hfM gamma)
    (commonCutoff_preserved hgM gamma)
  exact (rho_le_length ((f ∘ g) x)).trans_lt (hpres x hlen)

/-- Finite composition words do not accumulate one rank level per step:
the same common cutoff is invariant under every generator in the word. -/
theorem preserves_word {fs : List (Surreal.{u} → Surreal.{u})} {T : Ordinal.{u}}
    (hf : ∀ f ∈ fs, Preserves f T) : Preserves (fs.foldr Function.comp id) T := by
  induction fs with
  | nil => exact fun _ hx => hx
  | cons f fs ih =>
    exact preserves_comp (hf f (by simp))
      (ih (fun g hg => hf g (by simp only [List.mem_cons]; exact Or.inr hg)))

theorem bound_word_max_add_one {fs : List (Surreal.{u} → Surreal.{u})} {M : Ordinal.{u}}
    (hf : ∀ f ∈ fs, Bound f M) : Bound (fs.foldr Function.comp id) (M + 1) := by
  intro gamma x hx
  have hp := preserves_word (T := commonCutoff M gamma)
    (fun f hmem => commonCutoff_preserved (hf f hmem) gamma)
  exact (rho_le_length _).trans_lt (hp x (hx.trans_le (eps_le_commonCutoff M gamma)))

/-- An inner function of rank zero keeps the original epsilon slice, so
there is no loss in composing it with the outer function. -/
theorem bound_comp_inner_zero {f g : Surreal.{u} → Surreal.{u}} {a : Ordinal.{u}}
    (hf : Bound f a) (hg : Bound g 0) : Bound (f ∘ g) a := by
  intro gamma x hx
  have hgx := (partial_zero_iff _ _).mp (hg gamma) x hx
  exact hf gamma (g x) (length_lt_of_rho_lt (eps_omega_fixed gamma) hgx)

/-- If the outer rank is strictly smaller, the inner function's output
cutoff already consists of fixed points sufficient for the outer map. -/
theorem bound_comp_outer_lt {f g : Surreal.{u} → Surreal.{u}} {a b : Ordinal.{u}}
    (hf : Bound f a) (hg : Bound g b) (hab : a < b) : Bound (f ∘ g) b := by
  have hb : 0 < b := (Ordinal.zero_le a).trans_lt hab
  have hi : (1 : Ordinal.{u}) < b + 1 :=
    (Order.one_le_iff_pos.mpr hb).trans_lt (Order.lt_succ b)
  intro gamma x hx
  let T := phi (b + 1) gamma
  have heps : eps T = T := phi_fixed hi gamma
  have hlevel : phi (a + 1) T = T := phi_fixed (Order.succ_lt_succ hab) gamma
  have homega : omega0 ^ T = T := by
    simpa only [phi_zero] using phi_fixed (a := b + 1) (b := 0)
      (zero_lt_one.trans hi) gamma
  have hlen : length (g x) < T := length_lt_of_rho_lt homega (hg gamma x hx)
  have h := hf T (g x) (by simpa only [heps] using hlen)
  simpa only [hlevel] using h

/-- Ordinary ordinal addition, in outer-then-inner order, is also an upper
bound. The two bounds need not be comparable for infinite ordinal ranks. -/
theorem bound_comp_add {f g : Surreal.{u} → Surreal.{u}} {a b : Ordinal.{u}}
    (hf : Bound f a) (hg : Bound g b) : Bound (f ∘ g) (a + b) := by
  by_cases hb : b = 0
  · subst b
    simpa only [add_zero] using bound_comp_inner_zero hf hg
  · by_cases hab : a < b
    · exact bound_mono (bound_comp_outer_lt hf hg hab) (Ordinal.le_add_left b a)
    · have hba : b ≤ a := le_of_not_gt hab
      have h := bound_comp_max_add_one hf hg
      rw [max_eq_left hba] at h
      exact bound_mono h (add_le_add_left
        (Order.one_le_iff_pos.mpr (Ordinal.pos_iff_ne_zero.mpr hb)) a)

theorem vr_comp_le_max_add_one (f g : Surreal.{u} → Surreal.{u}) :
    VR (f ∘ g) ≤ max (VR f) (VR g) + 1 := by
  cases hf : VR f with
  | top => simp [hf]
  | coe a =>
    cases hg : VR g with
    | top => simp [hg]
    | coe b =>
      have hfa : Bound f a := bound_of_vr_le (by rw [hf])
      have hgb : Bound g b := bound_of_vr_le (by rw [hg])
      have h := vr_le_of_bound (bound_comp_max_add_one hfa hgb)
      simpa only [WithTop.coe_add, WithTop.coe_max, WithTop.coe_one, hf, hg] using h

theorem vr_comp_le_add (f g : Surreal.{u} → Surreal.{u}) :
    VR (f ∘ g) ≤ VR f + VR g := by
  cases hf : VR f with
  | top => simp [hf]
  | coe a =>
    cases hg : VR g with
    | top => simp [hg]
    | coe b =>
      have hfa : Bound f a := bound_of_vr_le (by rw [hf])
      have hgb : Bound g b := bound_of_vr_le (by rw [hg])
      have h := vr_le_of_bound (bound_comp_add hfa hgb)
      simpa only [WithTop.coe_add, hf, hg] using h

theorem vr_word_le_max_add_one {fs : List (Surreal.{u} → Surreal.{u})} {M : Ordinal.{u}}
    (hf : ∀ f ∈ fs, VR f ≤ ↑M) : VR (fs.foldr Function.comp id) ≤ ↑(M + 1) :=
  vr_le_of_bound (bound_word_max_add_one (fun f hmem => bound_of_vr_le (hf f hmem)))

theorem bound_word_zero {fs : List (Surreal.{u} → Surreal.{u})}
    (hf : ∀ f ∈ fs, Bound f 0) : Bound (fs.foldr Function.comp id) 0 := by
  induction fs with
  | nil =>
    intro gamma x hx
    simpa only [List.foldr_nil, id_eq, zero_add] using (rho_le_length x).trans_lt hx
  | cons f fs ih =>
    exact bound_comp_inner_zero (hf f (by simp))
      (ih (fun g hg => hf g (by simp only [List.mem_cons]; exact Or.inr hg)))

theorem vr_word_zero {fs : List (Surreal.{u} → Surreal.{u})}
    (hf : ∀ f ∈ fs, VR f = 0) : VR (fs.foldr Function.comp id) = 0 := by
  apply le_antisymm _ bot_le
  exact vr_le_of_bound (bound_word_zero
    (fun f hmem => bound_of_vr_le (by rw [hf f hmem]; exact le_rfl)))

/-- The previously checked pair attains the new maximum-plus-one bound. -/
theorem max_add_one_is_sharp :
    VR (q ∘ p : Surreal.{u} → Surreal.{u}) = max (VR q) (VR p) + 1 := by
  rw [vr_composite, vr_q, vr_p, max_self]
  norm_num

end Dissertation.B060
