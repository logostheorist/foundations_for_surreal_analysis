import SurrealAnalysis.NormalForms.Scales
import Mathlib.Data.Real.Archimedean

/-! Extract the real coefficient of a pure term without assuming a surreal
field or a real embedding. All comparisons on No use integer multiples. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
variable (e : Scale.{u}) {x y : Surreal.{u}}

def cuts (x : Surreal.{u}) : Set ℝ :=
  {r | ∃ (k : ℤ) (n : ℕ), 0 < n ∧ r = (k : ℝ) / n ∧ k * e.val ≤ n * x}

def ratio (x : Surreal.{u}) := sSup (e.cuts x)

theorem bounds (h : Dom x e.val) :
    ∃ N : ℕ, -(N * e.val) ≤ x ∧ x ≤ N * e.val := by
  obtain ⟨N,hN⟩ := h
  rw [abs_of_pos e.pos] at hN
  exact ⟨N,abs_le.mp hN⟩

theorem nonempty (h : Dom x e.val) : (e.cuts x).Nonempty := by
  obtain ⟨N,l,_⟩ := e.bounds h
  exact ⟨_, -(N : ℤ),1,Nat.one_pos,rfl,by simpa using l⟩

theorem ceiling_bound {j : ℤ} {m : ℕ} (hm : 0 < m)
    (hj : m * x ≤ j * e.val) : (j : ℝ) / m ∈ upperBounds (e.cuts x) := by
  rintro _ ⟨k,n,hn,rfl,hk⟩
  rw [div_le_div_iff (by exact_mod_cast hn) (by exact_mod_cast hm)]
  have h : ((k : Surreal.{u}) * m) * e.val ≤ ((j : Surreal.{u}) * n) * e.val := by
    calc
      _ = m * (k * e.val) := by rw [mul_comm (k : Surreal) _,mul_assoc]
      _ ≤ m * (n * x) := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      _ = n * (m * x) := mul_left_comm _ _ _
      _ ≤ n * (j * e.val) := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := by rw [← mul_assoc,mul_comm (n : Surreal)]
  have a := le_of_mul_le_mul_right h e.pos
  exact_mod_cast a

theorem bounded (h : Dom x e.val) : BddAbove (e.cuts x) := by
  obtain ⟨N,_,r⟩ := e.bounds h
  exact ⟨_,e.ceiling_bound (m := 1) (j := N) Nat.one_pos (by simpa using r)⟩

theorem lower (h : Dom x e.val) {k : ℤ} {n : ℕ} (hn : 0 < n)
    (hk : k * e.val ≤ n * x) : (k : ℝ) ≤ n * e.ratio x := by
  rw [mul_comm,← div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  exact le_csSup (e.bounded h) ⟨k,n,hn,rfl,hk⟩

theorem upper (h : Dom x e.val) {k : ℤ} {n : ℕ} (hn : 0 < n)
    (hk : n * x ≤ k * e.val) : n * e.ratio x ≤ (k : ℝ) := by
  rw [mul_comm,← le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  exact csSup_le (e.nonempty h) (e.ceiling_bound hn hk)

theorem approx (h : Dom x e.val) (n : ℕ) :
    ∃ k : ℤ, k * e.val ≤ n * x ∧ n * x ≤ (k+1 : ℤ) * e.val := by
  obtain ⟨N,l,r⟩ := e.bounds h
  have b : BddAbove {k : ℤ | k * e.val ≤ n * x} := by
    refine ⟨(n*N : ℕ),?_⟩
    intro k hk
    have a : (k : Surreal.{u}) * e.val ≤ ((n*N : ℕ) : Surreal.{u}) * e.val :=
      (show k * e.val ≤ n * x from hk).trans (by
        rw [Nat.cast_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
    exact_mod_cast le_of_mul_le_mul_right a e.pos
  have l' : ((-((n*N : ℕ) : ℤ)) : Surreal.{u}) * e.val ≤ n * x := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n)
  obtain ⟨k,hk,g⟩ := Int.exists_greatest_of_bdd b ⟨-((n*N : ℕ) : ℤ),by simp only [Set.mem_setOf_eq, Int.cast_neg]; exact l'⟩
  exact ⟨k,hk,le_of_not_gt (fun a => (not_le_of_gt (show k < k+1 by omega)) (g _ a.le))⟩

theorem ratio_add (ha : Dom x e.val) (hb : Dom y e.val) :
    e.ratio (x+y) = e.ratio x + e.ratio y := by
  have small (n : ℕ) (hn : 0 < n) :
      |e.ratio (x+y) - (e.ratio x + e.ratio y)| * n ≤ 2 := by
    obtain ⟨j,l,r⟩ := e.approx ha n
    obtain ⟨k,f,g⟩ := e.approx hb n
    have ll := e.lower ha hn l
    have rr := e.upper ha hn r
    have ff := e.lower hb hn f
    have gg := e.upper hb hn g
    have a := e.lower (ha.add hb) (k := j+k) hn (by
      rw [Int.cast_add,add_mul,mul_add]
      exact add_le_add l f)
    have b := e.upper (ha.add hb) (k := (j+1)+(k+1)) hn (by
      rw [Int.cast_add,add_mul,mul_add]
      exact add_le_add r g)
    push_cast at rr gg a b
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,abs_le]
    constructor <;> linarith only [a,b,ll,rr,ff,gg]
  by_contra e'
  have hp := abs_pos.mpr (sub_ne_zero.mpr e')
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / |e.ratio (x+y) - (e.ratio x + e.ratio y)| : ℝ)
  have q := (div_lt_iff₀ hp).mp hn
  have pn : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (div_nonneg (by norm_num) hp.le) hn)
  exact (not_le_of_gt q) (by rw [mul_comm]; exact small n pn)

def coeff (x : Surreal.{u}) (d : Scale.{u}) := d.ratio (term x d)

theorem coeff_add (x y : Surreal.{u}) : coeff (x+y) = coeff x + coeff y := by
  funext d
  unfold coeff
  rw [term_add,Pi.add_apply,Pi.add_apply]
  exact d.ratio_add (size_of_term _ _) (size_of_term _ _)

theorem ratio_zero : e.ratio 0 = 0 := by
  have a := e.ratio_add (Dom.zero _) (Dom.zero _)
  rw [zero_add] at a
  linarith

theorem nonzero_iff : coeff x e ≠ 0 ↔ e ∈ active x := by
  constructor
  · intro h t
    apply h
    unfold coeff
    rw [t,e.ratio_zero]
  intro h g
  obtain ⟨n,hn⟩ := term_dom h
  rw [abs_of_pos e.pos] at hn
  have pn : 0 < n := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,zero_mul] at hn
    exact (not_le_of_gt e.pos) hn
  unfold coeff at g
  rcases le_total 0 (term x e) with l|l
  · rw [abs_of_nonneg l] at hn
    have a := e.lower (size_of_term x e) (k := 1) pn (by simpa using hn)
    rw [g,mul_zero,Int.cast_one] at a
    exact (not_le_of_gt zero_lt_one) a
  · rw [abs_of_nonpos l,mul_neg] at hn
    have a := e.upper (size_of_term x e) (k := -1) pn (by
      rw [Int.cast_neg,Int.cast_one,neg_mul,one_mul]
      linarith only [hn])
    rw [g,mul_zero,Int.cast_neg,Int.cast_one] at a
    linarith

theorem coeff_injective : Function.Injective coeff.{u} := by
  intro a b h
  by_contra ne
  obtain ⟨d,hd⟩ := separation (sub_ne_zero.mpr ne)
  have v := coeff_add (a-b) b
  rw [sub_add_cancel,h] at v
  exact (d.nonzero_iff.mpr hd) (congrFun (add_right_cancel (v.symm.trans (zero_add _).symm)) d)

end Dissertation.B045.Scale
