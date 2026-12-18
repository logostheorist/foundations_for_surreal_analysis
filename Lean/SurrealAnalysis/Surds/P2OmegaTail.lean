import SurrealAnalysis.Surds.P2OmegaHalf

/-! The second length example in §4.2 works for any non-dyadic
real in the final position. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.Phase2.Cuesta Dissertation.Phase2.Signs.Facts
open Dissertation.B060 (length length_ordinal length_add_le)
open Scale (coeff)
open Ordinal _root_.Order
open scoped NaturalOps
local notation "W" => Ordinal.toSurreal omega0

theorem triple : (omega0+omega0) ♯ omega0 = (omega0:Ordinal.{u})+omega0+omega0 := by
  refine le_antisymm ?_ (add_le_nadd _ _)
  have p : Principal (· ♯ ·) (omega0:Ordinal.{u}) := by simpa using principal_natural (1:Ordinal.{u})
  apply (block_bound omega0_ne_zero p _ _).trans
  let a : Ordinal.{u} := omega0 + omega0
  have h : omega0 ∣ a := B045.dvd_add (dvd_refl _) (dvd_refl _)
  rw [block,mod_eq_zero_of_dvd h,mod_eq_zero_of_dvd (dvd_refl _),zero_nadd,add_zero,
    Ordinal.div_self omega0_ne_zero,nadd_one,Ordinal.mul_succ,div_mul_cancel omega0_ne_zero h]

theorem nondyadic_interval {x : Surreal.{u}} {e : Scale.{u}} (h : ¬dyadic (coeff x e)) :
    length (e.weak.trunc x) + omega0 ≤ length x := by
  have he : e ∈ Scale.active x :=
    (Scale.nonzero_iff _).mp (fun t => h (by rw [t];exact dyadic_zero))
  apply le_trans _ (e.strict.shorter x)
  apply add_le_of_forall_add_lt omega0_pos
  intro i l
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  induction n with
  | zero => simpa using Scale.grows he
  | succ n ih =>
    obtain ⟨_,a,b,_⟩ := Scale.cofinal_marks he h (ih (nat_lt_omega0 n))
    rw [Nat.cast_succ,← add_assoc,Ordinal.add_one_eq_succ]
    exact (succ_le_of_lt a).trans_lt b

theorem omega_tail (r : ℝ) (hr : ¬dyadic r) :
    length ((W : Surreal.{u}) * 2 + real r) = omega0 + omega0 + omega0 := by
  let x := (W : Surreal.{u}) + W
  let y := x + real r
  have l : length x = omega0 + omega0 := by
    unfold x
    rw [← emb_add,length_ordinal,omega_twice]
  rw [_root_.mul_two]
  apply le_antisymm
  · exact (length_add_le x _).trans
      ((nadd_le_nadd l.le (real_length r)).trans_eq triple)
  let d := (onto (1:Surreal.{u})).choose
  have v : d.val = W := omega_one
  have g : unitScale.val < d.val := by
    rw [v,unit_val,← emb_unit]
    exact toSurreal.strictMono one_lt_omega0
  have k : coeff y unitScale = r := by
    rw [show y = d.val + d.val + real r by rw [v],Scale.coeff_add,Pi.add_apply,
      Scale.coeff_add,Pi.add_apply,real_coeff,unit_val,single,if_pos rfl,
      if_neg (fun e => g.ne (congrArg Scale.val e.symm))]
    simp
  have eq : unitScale.weak.trunc y = x := by
    apply Scale.coeff_injective
    funext e
    rw [Scale.weak_coeff]
    split
    next u =>
      rw [show y = x+real r from rfl,Scale.coeff_add,Pi.add_apply,real_coeff,
        if_neg (fun t => u.ne (unit_val.trans t)),add_zero]
    next u =>
      rw [show x = d.val+d.val by rw [v],Scale.coeff_add,Pi.add_apply,single,
        if_neg (show d ≠ e from fun t => u (t ▸ g)),add_zero]
  have a := nondyadic_interval (x := y) (e := unitScale) (by rw [k]; exact hr)
  rw [eq,l] at a
  exact a

end Dissertation.Phase2.Measures
