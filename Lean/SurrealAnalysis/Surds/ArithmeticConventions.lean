import SurrealAnalysis.Surds.Products

/-! B052. Ordinary ordinal arithmetic uses + and *, natural arithmetic
uses ♯ and ⨳, and multiplication after embedding is surreal multiplication. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B049 Dissertation.B060
open scoped NaturalOps

theorem exact_implies_surd (a b : Surreal.{u})
    (h : length (a*b) ≤ length a ⨳ length b) : rho (a*b) ≤ rho a ⨳ rho b :=
  (leading_mono h).trans_eq (leading_product _ _)

theorem necessary_length_bound (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (h : ∀ x y : Surreal.{u}, length (x*y) ≤ F (length x) (length y))
    (a b : Ordinal.{u}) : a ⨳ b ≤ F a b := by
  simpa only [← emb_mul,length_ordinal] using h (toSurreal a) (toSurreal b)

theorem rho_on_ordinals (a b : Ordinal.{u}) :
    rho (toSurreal a * toSurreal b) = leading a ⨳ leading b := by
  rw [rho,← emb_mul,length_ordinal,leading_product]

theorem necessary_surd_bound (F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (h : ∀ x y : Surreal.{u}, rho (x*y) ≤ F (rho x) (rho y))
    (a b : Ordinal.{u}) : leading a ⨳ leading b ≤ F (leading a) (leading b) := by
  simpa only [rho_on_ordinals,show ∀ c : Ordinal.{u}, rho (toSurreal c) = leading c
    from fun c => by rw [rho,length_ordinal]] using h (toSurreal a) (toSurreal b)

theorem birthday_absorption :
    let a := toSurreal (omega0.{u}+1)
    let b := toSurreal (1+1 : Ordinal.{u})
    length b ≤ length a ∧ length a * length b < length (a*b) := by
  dsimp only
  rw [← emb_mul,length_ordinal,length_ordinal,length_ordinal]
  constructor
  · exact Order.succ_le_succ one_lt_omega0.le
  rw [mul_add_one,mul_one,nmul_add_one,nmul_one,← add_assoc,
    add_assoc omega0 1,one_add_omega0,add_one_eq_succ,add_one_eq_succ,
    succ_nadd,nadd_succ]
  exact Order.succ_lt_succ ((add_le_nadd _ _).trans_lt (Order.lt_succ _))

private theorem lost (a b : Ordinal.{u}) (ha : omega0 < a)
    (e : a+b = omega0+b) :
    omega0 ^ a * omega0 ^ b < omega0 ^ a ⨳ omega0 ^ b := by
  rw [← opow_add,e,opow_add]
  exact (mul_le_nmul _ _).trans_lt (nmul_lt_nmul_of_pos_right
    ((opow_lt_opow_iff_right one_lt_omega0).mpr ha) (opow_pos _ omega0_pos))

theorem surd_absorption :
    let a := toSurreal (omega0.{u} ^ (omega0+1+1))
    let b := toSurreal (omega0.{u} ^ (omega0+1))
    length b ≤ length a ∧ rho a * rho b < rho (a*b) ∧ rho b * rho a < rho (a*b) := by
  dsimp only
  rw [rho_on_ordinals,rho,rho,length_ordinal,length_ordinal,leading_power,leading_power]
  refine ⟨((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_succ _)).le,?_,?_⟩
  · apply lost (omega0+1+1) (omega0+1) ((Order.lt_succ _).trans (Order.lt_succ _))
    simp only [← add_assoc]; repeat rw [add_assoc _ 1 omega0,one_add_omega0]
  · rw [nmul_comm]
    apply lost (omega0+1) (omega0+1+1) (Order.lt_succ _)
    simp only [← add_assoc]; repeat rw [add_assoc _ 1 omega0,one_add_omega0]

end Dissertation.SurdReview
