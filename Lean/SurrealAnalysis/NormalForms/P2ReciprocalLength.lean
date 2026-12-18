import SurrealAnalysis.Atomic.NegativeKappa
import SurrealAnalysis.Exponential.P2SignGDyadic
import SurrealAnalysis.Surds.P2OmegaHalf

/-! Compare power comparability on positive infinite inputs with its
extension to reciprocals. Only cuts and dyadic parts are used. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures.Reciprocal
open Ordinal _root_.Order
open Dissertation.B060 (length length_ordinal length_zero)
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045
open Dissertation.Phase2.Signs Dissertation.Phase2.Signs.Growth
open Dissertation.Phase2.Cuesta
local notation "ι" => Ordinal.toSurreal

private theorem early {A : Sides.{u}} {x : Surreal.{u}} {t : Ordinal.{u}}
    (p : Presents A x) (l : ∀ y ∈ A.L, length y < t) (r : ∀ y ∈ A.R, length y < t) :
    length x ≤ t := by
  apply le_of_not_gt
  intro h
  let z := restrict x t h.le
  have e : length z = t := length_restrict t h.le
  have b : Between (splitAt (length z) z) x := birthday_cone.mpr (restrict_prefix t h.le)
  have a : Between A z := by
    constructor
    · intro y hy
      rcases lt_trichotomy y z with g|g|g
      · exact g
      · exact ((l y hy).ne ((congrArg length g).trans e)).elim
      exact ((b.2 y ⟨(l y hy).trans_eq e.symm,g⟩).not_le (p.1.1 y hy).le).elim
    intro y hy
    rcases lt_trichotomy z y with g|g|g
    · exact g
    · exact ((r y hy).ne ((congrArg length g.symm).trans e)).elim
    exact ((b.1 y ⟨(r y hy).trans_eq e.symm,g⟩).not_le (p.1.2 y hy).le).elim
  exact h.not_le ((p.2 z a).trans_eq e)

abbrev W (a : Ordinal.{u}) := omegaMap (-ι a)

theorem shortest (a : Ordinal.{u}) (n : ℕ) {x : Surreal.{u}}
    (p : 0 < x) (q : x ≤ (scale a).part n) : Extends ((scale a).part n) x := by
  cases n with
  | zero =>
    rw [Scale.part_zero] at *
    apply Dissertation.B025.simplest (omega_uniform (negative_cut a))
    constructor
    · rintro _ (rfl|⟨_,h,_⟩)
      · exact p
      exact h.elim
    exact fun y h => lt_of_le_of_lt q ((omega_uniform (negative_cut a)).1.2 y h)
  | succ n =>
    apply Dissertation.B025.simplest (part_cut a n)
    constructor
    · rintro _ rfl; exact p
    rintro _ rfl
    exact lt_of_le_of_lt q ((part_cut a n).1.2 _ rfl)

theorem part_length (a : Ordinal.{u}) (n : ℕ) :
    length ((scale a).part n) = length (W a) + n := by
  induction n with
  | zero => rw [Scale.part_zero,Nat.cast_zero,add_zero]; rfl
  | succ n ih =>
    rw [Ordinal.natCast_succ,Ordinal.add_succ,← ih]
    have q := (part_cut a n).1.2 _ rfl
    refine le_antisymm (early (part_cut a n) ?_ ?_) (succ_le_iff.mpr
      (prior_shorter ⟨shortest a n ((scale a).part_pos _) q.le,q.ne'⟩))
    · rintro _ rfl; rw [length_zero]; exact succ_pos _
    rintro _ rfl; exact lt_succ _

theorem part_value (a : Ordinal.{u}) (n : ℕ) :
    (scale a).part n = W a / 2^n := by
  rw [Scale.part,half_eq,div_mul_eq_mul_div,one_mul]; rfl

theorem upper (a : Ordinal.{u}) : length (W a) ≤ 1 + omega0 * a := by
  induction a using WellFoundedLT.induction
  rename_i a ih
  apply early (omega_uniform (negative_cut a))
  · rintro _ (rfl|⟨_,h,_⟩)
    · rw [length_zero]; exact zero_lt_one.trans_le (Ordinal.le_add_right _ _)
    exact h.elim
  rintro _ ⟨_,⟨b,l,rfl⟩,n,rfl⟩
  change length (W b / 2^n) < _
  rw [← part_value,part_length]
  have g := add_le_add_left (mul_le_mul_left' (succ_le_iff.mpr l) omega0) (1 : Ordinal.{u})
  rw [Ordinal.mul_succ,← add_assoc] at g
  exact ((add_le_add_right (ih b l) _).trans_lt
    (add_lt_add_left (nat_lt_omega0 n) _)).trans_le g

theorem lower (a : Ordinal.{u}) : omega0 * a ≤ length (W a) := by
  induction a using Ordinal.limitRecOn with
  | H₁ => simp
  | H₂ b ih =>
    rw [Ordinal.mul_succ,add_le_of_limit isLimit_omega0]
    intro j hj
    obtain ⟨n,rfl⟩ := lt_omega0.mp hj
    have lt : W (succ b) < (scale b).part n := by
      rw [part_value]
      exact (omega_uniform (negative_cut (succ b))).1.2 _
        ⟨_,⟨b,lt_succ _,rfl⟩,n,rfl⟩
    have e : length ((scale b).part n) ≤ length (W (succ b)) :=
      (shortest b n (omega_pos _) lt.le).1
    rw [part_length] at e
    exact (add_le_add_right ih _).trans e
  | H₃ a l ih =>
    apply (mul_le_of_limit l).mpr
    intro b h
    exact (ih b h).trans (prior_shorter (Dissertation.CutReview.om_prior
      (Dissertation.LogAtomic.neg_prior h))).le

theorem negative_length (a : Ordinal.{u}) :
    length (omegaMap (-ι a)) = 1 + omega0 * a := by
  rcases eq_or_ne a 0 with rfl|h
  · rw [Dissertation.B049.emb_zero,neg_zero,Dissertation.CutReview.om_zero,
      Facts.length_one,mul_zero,add_zero]
  refine le_antisymm (upper a) ?_
  have e : omega0 ≤ omega0 * a := by
    simpa using mul_le_mul_left' (one_le_iff_pos.mpr (Ordinal.pos_iff_ne_zero.mpr h)) omega0
  rw [one_add_of_omega0_le e]
  exact lower a

theorem comparison :
    let x := omegaMap (omegaMap (1 : Surreal.{u}))
    length x = omega0 ^ omega0 ∧ length x⁻¹ = omega0 * omega0 ∧ length x⁻¹ < length x := by
  dsimp only
  rw [omega_one,← omega_neg]
  have f : length (omegaMap (ι omega0.{u})) = omega0 ^ omega0 := by
    rw [Dissertation.Passing.omega_ordinal,length_ordinal]
  have g : length (W omega0.{u}) = omega0 * omega0 := by
    apply le_antisymm _ (lower _)
    exact (upper _).trans_eq (one_add_of_omega0_le (by
      simpa using mul_le_mul_left' (one_lt_omega0.{u}).le omega0))
  refine ⟨f,g,g.trans_lt (lt_of_lt_of_eq ?_ f.symm)⟩
  rw [← pow_two,← Ordinal.opow_natCast]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (nat_lt_omega0 _)

end Dissertation.Phase2.Measures.Reciprocal
