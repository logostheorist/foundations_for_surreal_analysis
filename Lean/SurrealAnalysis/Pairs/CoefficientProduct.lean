import SurrealAnalysis.Pairs.PowerAdd
noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045
open Dissertation.B045.Scale
variable {e f d : Scale.{u}} {x y : Surreal.{u}}

theorem coord_mono (h : Dom x e.val) (g : Dom y e.val) (l : x ≤ y) :
    e.coordinate x ≤ e.coordinate y := by
  have dh := g.add (domNeg h)
  rw [← sub_eq_add_neg] at dh
  have p : 0 ≤ e.strict.trunc (y-x) := by
    by_contra! lt
    have q := e.strict.smaller (show |0-(y-x)| ≤ |e.strict.trunc (y-x)-(y-x)| by
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];linarith)
      (e.strict.close (y-x))
    rw [e.strict.unique (by intro z _; rw [Dissertation.B060.length_zero];exact Ordinal.zero_le _) q] at lt
    exact lt.false
  have q : 0 ≤ e.coordinate (y-x) := by
    change 0 ≤ e.ratio (term (y-x) e)
    have u := e.lower (size_of_term (y-x) e) (k := 0) Nat.one_pos (by
      rw [term,e.weak.trunc_zero dh]; simpa using p)
    simpa using u
  rwa [map_sub,sub_nonneg] at q

theorem coord_scale (e f : Scale.{u}) (h : Dom x e.val) (g : Dom y f.val) (p : 0 ≤ y) :
    (scaleProduct e f).coordinate (x*y) =
    e.coordinate x * (scaleProduct e f).coordinate (e.val*y) := by
  let T := (scaleProduct e f).coordinate
  have v : 0 ≤ T (e.val*y) := by
    rw [← T.map_zero]
    exact coord_mono (Dom.zero _) (times (Dom.refl _) g) (mul_nonneg e.pos.le p)
  have small (n : ℕ) (_hn : 0 < n) :
      |T (x*y) - e.coordinate x * T (e.val*y)| * n ≤ T (e.val*y) := by
    obtain ⟨k,l,r⟩ := e.approx h n
    have ints (j : ℤ) : Dom (j*e.val) e.val := by
      simpa using e.grid_weak 0 j
    have nat : Dom (n*x) e.val := by
      obtain ⟨m,hm⟩ := h
      refine ⟨n*m,?_⟩
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    have ll : (k:ℝ) ≤ n * e.coordinate x := by
      have a := coord_mono (e := e) (ints k) nat l
      rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,
        show e.coordinate e.val = 1 from e.coeff_one,mul_one] at a
      exact a
    have rr : n * e.coordinate x ≤ ((k+1:ℤ):ℝ) := by
      have a := coord_mono (e := e) nat (ints (k+1)) r
      rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,
        show e.coordinate e.val = 1 from e.coeff_one,mul_one] at a
      exact a
    have a := coord_mono (e := scaleProduct e f) (times (ints k) g) (times nat g)
      (mul_le_mul_of_nonneg_right l p)
    have b := coord_mono (e := scaleProduct e f) (times nat g) (times (ints (k+1)) g)
      (mul_le_mul_of_nonneg_right r p)
    rw [mul_assoc,mul_assoc,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,
        ← nsmul_eq_mul,map_nsmul,nsmul_eq_mul] at a b
    push_cast at rr b
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,abs_le]
    unfold T at *
    constructor <;> linarith only [a,b,mul_le_mul_of_nonneg_right ll v,mul_le_mul_of_nonneg_right rr v]
  by_contra ne
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (T (e.val*y) / |T (x*y) - e.coordinate x * T (e.val*y)|)
  have q := (div_lt_iff₀ hp).mp hn
  have pn : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (div_nonneg v hp.le) hn)
  exact (not_le_of_gt q) (by rw [mul_comm]; exact small n pn)

theorem coord_product (h : Dom x e.val) (g : Dom y f.val) :
    (scaleProduct e f).coordinate (x*y) = e.coordinate x * f.coordinate y := by
  have unit (z : Surreal.{u}) (hz : Dom z f.val) :
      (scaleProduct e f).coordinate (e.val*z) = f.coordinate z := by
    rw [mul_comm,show scaleProduct e f = scaleProduct f e from Scale.ext_val (mul_comm _ _),
      coord_scale f e hz (Dom.refl _) e.pos.le,
      show (scaleProduct f e).coordinate (f.val*e.val) = 1 from (scaleProduct f e).coeff_one,mul_one]
  rcases le_total 0 y with l|l
  · rw [coord_scale e f h g l,unit y g]
  have t := coord_scale e f h (domNeg g) (neg_nonneg.mpr l)
  rw [unit _ (domNeg g),mul_neg,map_neg,map_neg,mul_neg,neg_inj] at t
  exact t
end Dissertation.B047
