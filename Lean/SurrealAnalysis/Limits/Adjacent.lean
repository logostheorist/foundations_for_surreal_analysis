import SurrealAnalysis.Limits.ProductLimit

/-! Separate checks on the neighboring reciprocal and composition proofs.
These statements are independent of the B032 product proof. -/
noncomputable section
universe u
namespace Dissertation.Limits
open Dissertation.B025 Dissertation.CutReview

/-- The last displayed reciprocal majorant is exactly ε. -/
theorem reciprocal_endpoint {K : Type*} [LinearOrderedField K] {l : K}
    (nz : l ≠ 0) (ε : K) :
    1/|l| * (2/|l|) * (l^2*ε/2) = ε := by
  have p := (abs_pos.mpr nz).ne'
  rw [← sq_abs l,div_mul_div_comm,div_mul_div_comm,← sq]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ p) (by norm_num : (2:K) ≠ 0))).mpr
  ring

/-- On the actual quotient use a reciprocal defined only on the germ.
The two reciprocal equations are explicit hypotheses. -/
theorem reciprocal_limit {f g : Surreal.{u} → Surreal.{u}} {a l m : Surreal.{u}}
    (hf : Numeric f a l) (inv : l*m = 1)
    (nearInv : EventuallyAt a (fun x => f x * g x = 1)) :
    Numeric g a m := by
  have hp : 0 < |l| := abs_pos.mpr (left_ne_zero_of_mul_eq_one inv)
  obtain ⟨w,hw,wl⟩ := dense hp
  apply deltaep.mpr
  intro ε he
  have low := deltaep.mp hf (|l|-w) (sub_pos.mpr wl)
  have small := deltaep.mp hf (ε*w*|l|) (mul_pos (mul_pos he hw) hp)
  obtain ⟨d,hd,k⟩ := nearInv.both (low.both small)
  refine ⟨d,hd,fun x hx => ?_⟩
  obtain ⟨ix,u,v⟩ := k x hx
  have fx : w < |f x| := by
    have tri := abs_add (l-f x) (f x)
    rw [sub_add_cancel,abs_sub_comm] at tri
    linarith
  have eq : (g x - m)*f x*l = l - f x := by
    calc
      _ = (f x * g x)*l - (l*m)*f x := by ring
      _ = _ := by rw [ix,inv,one_mul,one_mul]
  have b := congrArg abs eq
  rw [abs_mul,abs_mul,abs_sub_comm l] at b
  have r := (b.trans_lt v).trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left fx he) hp)
  exact lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right r hp.le) (hw.trans fx).le

/-- Punctured approach to a function's own value allows the center as well. -/
theorem continuous_iff {F : Surreal.{u} → Surreal.{u}} {x : Surreal.{u}} :
    AtPoint F x ↔ Numeric F x (F x) := by
  rw [deltaep]
  constructor
  · intro h ε he
    obtain ⟨d,hd,w⟩ := h ε he
    refine ⟨d,hd,fun y hy => ?_⟩
    dsimp only
    rw [abs_sub_comm]
    exact w y (by rw [abs_sub_comm]; exact hy.2)
  · intro h ε he
    obtain ⟨d,hd,w⟩ := h ε he
    refine ⟨d,hd,fun y hy => ?_⟩
    by_cases e : y = x
    · simpa [e] using he
    rw [abs_sub_comm]
    exact w y ⟨abs_sub_pos.mpr e,by rwa [abs_sub_comm]⟩

theorem composition_limit {f g : Surreal.{u} → Surreal.{u}} {a m : Surreal.{u}}
    (hg : Numeric g a m) (hf : Numeric f m (f m)) :
    Numeric (fun x => f (g x)) a (f m) := by
  apply deltaep.mpr
  intro ε he
  obtain ⟨d,hd,k⟩ := continuous_iff.mpr hf ε he
  obtain ⟨t,ht,w⟩ := deltaep.mp hg d hd
  refine ⟨t,ht,fun x hx => ?_⟩
  dsimp only
  rw [abs_sub_comm]
  exact k (g x) (by rw [abs_sub_comm]; exact w x hx)

end Dissertation.Limits
