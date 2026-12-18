import SurrealAnalysis.NormalForms.P2CuestaCoefficients

/-! §2.3. The genetic product gives the coefficient formula with
multiplication on the left. The printed addition fails in P2CuestaFacts. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta
open Dissertation.B045 Dissertation.B047 Dissertation.B025 Dissertation.SurdReview
open Dissertation.Phase2.Arithmetic
variable {x y z t a b : Surreal.{u}} {r s : ℝ}

theorem tiny_product (l : z < y) (hs : 0 < s) (r : ℝ) :
    omegaMap z * real r < omegaMap y * real s := by
  obtain ⟨d,rfl⟩ := onto z
  obtain ⟨e,rfl⟩ := onto y
  rw [scale_value,scale_value]
  by_contra! g
  exact Scale.smaller (power_lt.mp l)
    ((scaled_dom e hs.ne').trans ((posDom (scaled_pos _ hs).le g).trans (real_scaled_dom _ _)))

theorem shift_closure (h : x ∈ (omegaSides (canonical y)).L) (r : ℝ) :
    ∃ b ∈ (omegaSides (canonical y)).L, x * real r ≤ b := by
  rcases h with rfl|⟨z,hz,n,rfl⟩
  · exact ⟨0,.inl rfl,by simp⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (n*r)
  refine ⟨_,.inr ⟨z,hz,m,rfl⟩,?_⟩
  have v := real_strict.{u} hm
  rw [map_mul,map_natCast,map_natCast] at v
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left v.le (omega_pos _).le

theorem upper_forces (h : x ∈ (omegaSides (canonical y)).R)
    (hs : 0 < s) (r : ℝ) : omegaMap y * real r < x * real s := by
  obtain ⟨z,hz,n,rfl⟩ := h
  have v := tiny_product hz.2 (div_pos hs (by positivity : (0:ℝ) < 2^n)) r
  rwa [map_div₀,map_pow,map_ofNat,← mul_div_assoc,← div_mul_eq_mul_div₀] at v

def perturbed (y : Surreal.{u}) (r : ℝ) : Sides.{u} :=
  ⟨{p | ∃ a ∈ (canonical (real r)).L, ∃ x ∈ (omegaSides (canonical y)).L, omegaMap y * a + x = p},
   {p | ∃ b ∈ (canonical (real r)).R, ∃ x ∈ (omegaSides (canonical y)).L, omegaMap y * b - x = p}⟩

theorem small_shift (h : x ∈ (omegaSides (canonical y)).L) (hs : 0 < s) :
    x < omegaMap y * real s := by
  rcases h with rfl|⟨z,hz,n,rfl⟩
  · exact mul_pos (omega_pos _) ((map_zero real).symm.trans_lt (real_strict hs))
  · simpa using tiny_product hz.2 hs n

theorem perturbed_between (y : Surreal.{u}) (r : ℝ) :
    Between (perturbed y r) (omegaMap y * real r) := by
  constructor
  · rintro _ ⟨a,ha,x,hx,rfl⟩
    obtain ⟨s,_,rfl⟩ := real_option ha.1
    have k := small_shift hx (sub_pos.mpr (real_strict.lt_iff_lt.mp ha.2))
    rw [map_sub,mul_sub] at k
    exact add_lt_of_lt_sub_left k
  · rintro _ ⟨a,ha,x,hx,rfl⟩
    obtain ⟨s,_,rfl⟩ := real_option ha.1
    have k := small_shift hx (sub_pos.mpr (real_strict.lt_iff_lt.mp ha.2))
    rw [map_sub,mul_sub] at k
    exact lt_sub_comm.mp k

theorem real_product_corners (hr : ¬ ∃ k : ℤ, r = k) (h : Between (perturbed y r) t) :
    Between (product (omegaSides (canonical y)) (canonical (real r)) (omegaMap y) (real r)) t := by
  obtain ⟨⟨l,hl⟩,⟨u,hu⟩⟩ := two_sides.{u} hr
  obtain ⟨p,_,rfl⟩ := real_option hl.1
  obtain ⟨q,_,rfl⟩ := real_option hu.1
  have l : omegaMap y * real p < t := by simpa using h.1 _ ⟨_,hl,0,.inl rfl,rfl⟩
  have u : t < omegaMap y * real q := by simpa using h.2 _ ⟨_,hu,0,.inl rfl,rfl⟩
  constructor
  · rintro _ ⟨x,a,⟨hx,ha⟩|⟨hx,ha⟩,rfl⟩
    · obtain ⟨s,_,rfl⟩ := real_option ha.1
      obtain ⟨b,hb,v⟩ := shift_closure hx (r-s)
      rw [map_sub,mul_sub] at v
      refine lt_of_le_of_lt ?_ (h.1 _ ⟨_,ha,_,hb,rfl⟩)
      change corner _ _ _ _ ≤ omegaMap y * real s + b
      unfold corner
      linarith
    · obtain ⟨s,_,rfl⟩ := real_option ha.1
      have v := upper_forces hx (sub_pos.mpr (real_strict.lt_iff_lt.mp ha.2)) (s-p)
      rw [map_sub,map_sub,mul_sub,mul_sub] at v
      unfold corner
      linarith
  · rintro _ ⟨x,a,⟨hx,ha⟩|⟨hx,ha⟩,rfl⟩
    · obtain ⟨s,_,rfl⟩ := real_option ha.1
      obtain ⟨b,hb,v⟩ := shift_closure hx (s-r)
      rw [map_sub,mul_sub] at v
      refine lt_of_lt_of_le (h.2 _ ⟨_,ha,_,hb,rfl⟩) ?_
      change omegaMap y * real s - b ≤ corner _ _ _ _
      unfold corner
      linarith
    · obtain ⟨s,_,rfl⟩ := real_option ha.1
      have v := upper_forces hx (sub_pos.mpr (real_strict.lt_iff_lt.mp ha.2)) (q-s)
      rw [map_sub,map_sub,mul_sub,mul_sub] at v
      unfold corner
      linarith

theorem perturbed_formula (y : Surreal.{u}) (hr : ¬ ∃ k : ℤ, r = k) :
    Presents (perturbed y r) (omegaMap y * real r) :=
  ⟨perturbed_between _ _,fun _ h =>
    (product_uniform (omega_canonical y) (canonical_presents _)).2 _ (real_product_corners hr h)⟩

theorem unperturbed_formula (h : (canonical y).L = ∅) (hr : ¬ ∃ k : ℤ, r = k) :
    Presents (scaledOptions y r) (omegaMap y * real r) := by
  have t : perturbed y r = scaledOptions y r := by
    apply sides_ext <;> intro p <;> simp [perturbed,scaledOptions,omegaSides,h]
  rw [← t]
  exact perturbed_formula y hr

/-- Both alternatives of item (5). -/
theorem scaled_formula (h : ¬ dyadic r ∨
    (dyadic r ∧ (¬ ∃ k : ℤ, r = k) ∧ (canonical y).L = ∅)) :
    Presents (scaledOptions y r) (omegaMap y * real r) :=
  h.elim (nondyadic_cut y) fun k => unperturbed_formula k.2.2 k.2.1

def multiplicativeDyadic (y : Surreal.{u}) (r : ℝ) : Sides.{u} :=
  ⟨{p | ∃ a ∈ (canonical (real r)).L, ∃ z ∈ (canonical y).L, ∃ n : ℕ,
    omegaMap y * a + omegaMap z * n = p},
   {p | ∃ b ∈ (canonical (real r)).R, ∃ z ∈ (canonical y).L, ∃ n : ℕ,
    omegaMap y * b - omegaMap z * n = p}⟩

theorem multiplicative_formula (h : (canonical y).L.Nonempty) (hr : ¬ ∃ k : ℤ, r = k) :
    Presents (multiplicativeDyadic y r) (omegaMap y * real r) := by
  obtain ⟨v,hv⟩ := h
  have t : perturbed y r = multiplicativeDyadic y r := by
    apply sides_ext
    · intro p
      constructor
      · rintro ⟨a,ha,x,hx,rfl⟩
        rcases hx with rfl|⟨z,hz,n,rfl⟩
        · exact ⟨_,ha,_,hv,0,by simp⟩
        exact ⟨_,ha,_,hz,n,rfl⟩
      · rintro ⟨a,ha,z,hz,n,rfl⟩
        exact ⟨_,ha,_,.inr ⟨_,hz,n,rfl⟩,rfl⟩
    · intro p
      constructor
      · rintro ⟨a,ha,x,hx,rfl⟩
        rcases hx with rfl|⟨z,hz,n,rfl⟩
        · exact ⟨_,ha,_,hv,0,by simp⟩
        exact ⟨_,ha,_,hz,n,rfl⟩
      · rintro ⟨a,ha,z,hz,n,rfl⟩
        exact ⟨_,ha,_,.inr ⟨_,hz,n,rfl⟩,rfl⟩
  rw [← t]
  exact perturbed_formula y hr

end Dissertation.Phase2.Cuesta
