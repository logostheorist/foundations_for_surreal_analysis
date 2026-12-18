import SurrealAnalysis.Prefixes.P2GridProduct
import SurrealAnalysis.Runs.P2SignProducts

/-! Addendum 13. A product with a fixed positive pure factor is
the simplest number between the products of its bracketing prefixes. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open scoped Dissertation.Phase2.Cuesta
open Dissertation.Phase2.Cuesta

structure Single (d : Scale.{u}) (x : Surreal.{u}) : Prop where
  simple : d.strict.Simple x
  dom : Dom x d.val

theorem Single.term_eq (h : Single d x) : term x d = x := by
  rw [term,d.strict.same h.simple,d.weak.trunc_zero h.dom,_root_.sub_zero]

theorem Single.grid (d : Scale.{u}) (n : ℕ) (k : ℤ) : Single d (k*d.part n) :=
  ⟨d.simple_int n k,d.grid_weak n k⟩

theorem Single.mul (a : Single d x) (b : Single e y) : Single (scaleProduct d e) (x*y) := by
  refine ⟨?_,times a.dom b.dom⟩
  have f := Signs.Facts.pure_characterization a.simple a.dom
  have g := Signs.Facts.pure_characterization b.simple b.dom
  rw [f,g,← pure_eq,← pure_eq,pure_mul]
  exact (pure_term _ _ ▸ Scale.pure _ _ : (scaleProduct d e).strict.Simple _)

theorem Bound.swap (h : Bound x y) : Bound y x := by
  unfold Bound
  rw [mul_comm,nmul_comm]
  exact h

theorem Bound.zero_left (y : Surreal.{u}) : Bound 0 y := by
  unfold Bound
  rw [zero_mul,length_zero]
  exact Ordinal.zero_le _

theorem extend_positive (hx : Single d x) (hy : Single e y) (p : 0 < x) (q : 0 < y)
    (onGrid : ∀ n : ℕ, ∀ k : ℕ, 0 < k → Bound (k*d.part n) y) : Bound x y := by
  have positive (n : ℕ) (k : ℤ) (h : 0 ≤ k*d.part n) : Bound (k*d.part n) y := by
    rcases h.eq_or_lt with g|g
    · rw [← g]
      exact Bound.zero_left _
    have l : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left g (d.part_pos _).le)
    lift k to ℕ using l.le
    rw [Int.cast_natCast]
    exact onGrid n k (by omega)
  by_cases h : dyadic (coeff x d)
  · obtain ⟨n,k,hk⟩ := h
    have w := (Scale.grid x d n k).mpr hk
    rw [hx.term_eq] at w
    exact w.symm ▸ positive n k (p.le.trans_eq w)
  have br (n : ℕ) : ∃ k : ℤ, k*d.part n < x ∧ x < (k+1:ℤ)*d.part n ∧
      (k*d.part n) ≼ x ∧ ((k+1:ℤ)*d.part n) ≼ x := by
    obtain ⟨k,hk⟩ := Scale.bracket h n
    dsimp only at hk
    rw [hx.term_eq] at hk
    exact ⟨k,hk⟩
  choose k hk using br
  let a := fun n => (k n:Surreal.{u}) * d.part n
  let b := fun n => ((k n+1:ℤ):Surreal.{u}) * d.part n
  have la (n) : a n < x := (hk n).1
  have lb (n) : x < b n := (hk n).2.1
  have diff (n) : b n - a n = d.part n := by
    dsimp [a,b]
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,add_sub_cancel_left]
  have py : 0 < length y := Ordinal.pos_iff_ne_zero.mpr (mt Signs.length_eq_zero_iff.mp q.ne')
  apply birth_of_simplest (I := ULift.{u} ℕ) (J := ULift.{u} ℕ)
    (fun n => a n.down * y) (fun n => b n.down * y) (x*y)
  · exact fun i j => mul_lt_mul_of_pos_right ((la _).trans (lb _)) q
  · intro z l r
    apply (hx.mul hy).simple
    have tiny : d.strict.mem (z/y-x) := by
      apply confined
      intro n
      have lo := (lt_div_iff₀ q).mpr (l ⟨n⟩)
      have hi := (div_lt_iff₀ q).mpr (r ⟨n⟩)
      exact abs_lt.mpr ⟨by linarith only [lo,lb n,diff n],by linarith only [hi,la n,diff n]⟩
    intro big
    apply tiny
    apply cancelDom e.pos
    apply Dom.trans (y := (z/y-x)*y)
    · rwa [sub_mul,div_mul_cancel₀ _ q.ne']
    exact times (Dom.refl _) hy.dom
  · rintro ⟨n⟩
    have l : 0 ≤ k n + 1 := Int.cast_nonneg.mp (pos_of_mul_pos_left (p.trans (lb n)) (d.part_pos _).le).le
    have m : 0 ≤ k n := by
      by_contra! t
      have v : b n = 0 := by unfold b; rw [show k n + 1 = 0 by omega,Int.cast_zero,zero_mul]
      exact (p.trans (lb n)).ne v.symm
    exact (positive n _ (mul_nonneg (Int.cast_nonneg.mpr m) (d.part_pos _).le)).trans_lt
      (nmul_lt_nmul_of_pos_right (shorter (hk n).2.2.1 (la n).ne) py)
  · rintro ⟨n⟩
    exact (positive n _ (p.trans (lb n)).le).trans_lt
      (nmul_lt_nmul_of_pos_right (shorter (hk n).2.2.2 (lb n).ne') py)

end Dissertation.Phase2.PureLengths
