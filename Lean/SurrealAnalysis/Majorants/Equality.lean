import SurrealAnalysis.Surds.SurdReview

/-! B050. All subtractions below, except g - H in the cofinality proof,
take place in the surreal field. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B049
open scoped NaturalOps
local notation "ι" => Ordinal.toSurreal

theorem deficit_nonneg (x : Surreal.{u}) : 0 ≤ deficit x :=
  sub_nonneg.mpr (major x)

theorem deficit_zero (x : Surreal.{u}) :
    deficit x = 0 ↔ ∃ a : Ordinal.{u}, x = ι a := by
  refine ⟨fun h => ⟨alpha x,(sub_eq_zero.mp h).symm⟩, ?_⟩
  rintro ⟨a,rfl⟩
  rw [deficit,majorant,fixed,_root_.sub_self]

theorem deficit_sum (x y : Surreal.{u}) :
    deficit x + deficit y = ι (alpha x ♯ alpha y) - (x+y) := by
  rw [emb_add,deficit,deficit,sub_add_sub_comm]
  rfl

theorem additive_defect (x y : Surreal.{u}) :
    deficit x + deficit y - deficit (x+y) =
      majorant x + majorant y - majorant (x+y) := by
  rw [deficit_sum,emb_add,deficit,sub_sub_sub_cancel_right]
  rfl

theorem deficit_subadditive (x y : Surreal.{u}) :
    deficit (x+y) ≤ deficit x + deficit y := by
  rw [deficit_sum,deficit]
  exact sub_le_sub_right (toSurreal.monotone (alpha_add x y)) _

theorem alpha_zero_iff (x : Surreal.{u}) : alpha x = 0 ↔ x ≤ 0 := by
  rw [← emb_zero]
  exact ⟨fun h => h ▸ major x, fun h => le_antisymm (least h) (Ordinal.zero_le _)⟩

theorem nonpositive (x y : Surreal.{u}) (hx : x ≤ 0) (hy : y ≤ 0) :
    alpha (x+y) = alpha x ♯ alpha y ∧ alpha (x+y) = 0 := by
  rw [(alpha_zero_iff _).mpr hx,(alpha_zero_iff _).mpr hy,nadd_zero]
  have h := (alpha_zero_iff _).mpr (add_nonpos hx hy)
  exact ⟨h,h⟩

theorem cell (x : Surreal.{u}) (A : Ordinal.{u}) :
    alpha x = A ↔ x ≤ ι A ∧ ∀ g < A, ι g < x := by
  constructor
  · rintro rfl
    exact ⟨major x,fun _ h => lt_of_not_ge fun l => h.not_le (least l)⟩
  · exact fun h => le_antisymm (least h.1)
      (le_of_not_gt fun l => (h.2 _ l).not_le (major x))

theorem sum_iff (x y : Surreal.{u}) :
    alpha (x+y) = alpha x ♯ alpha y ↔ ∀ g < alpha x ♯ alpha y, ι g < x+y := by
  rw [cell,and_iff_right ((major _).trans (toSurreal.monotone (alpha_add x y)))]

theorem sum_deficit_iff (x y : Surreal.{u}) :
    alpha (x+y) = alpha x ♯ alpha y ↔
    ∀ g < alpha x ♯ alpha y, deficit x + deficit y < ι (alpha x ♯ alpha y) - ι g := by
  simp only [sum_iff,deficit_sum,sub_lt_sub_iff_left]

theorem translate_iff (x y : Surreal.{u}) :
    alpha (x+y) = alpha x ↔ y ≤ deficit x ∧ ∀ g < alpha x, ι g - x < y := by
  rw [cell,deficit,le_sub_iff_add_le']
  simp only [majorant,sub_lt_iff_lt_add']

theorem translate_nonneg (x y : Surreal.{u}) (hy : 0 ≤ y) :
    alpha (x+y) = alpha x ↔ y ≤ deficit x := by
  exact ⟨fun h => ((translate_iff _ _).mp h).1,fun h =>
    le_antisymm (least (le_sub_iff_add_le'.mp h)) (mono (le_add_of_nonneg_right hy))⟩

theorem emb_unit : ι (1 : Ordinal.{u}) = 1 := by
  have h : ι (1 : Ordinal.{u}) ≠ 0 := by
    rw [← emb_zero]
    exact toSurreal.injective.ne one_ne_zero
  apply mul_left_cancel₀ h
  rw [← emb_mul,one_nmul,mul_one]

theorem emb_succ (a : Ordinal.{u}) : ι (Order.succ a) = ι a + 1 := by
  rw [← nadd_one,emb_add,emb_unit]

theorem below_succ (x : Surreal.{u}) (a : Ordinal.{u}) :
    (∀ g < Order.succ a, ι g < x) ↔ ι a < x :=
  ⟨fun h => h _ (Order.lt_succ _),fun h _ l =>
    (toSurreal.monotone (Order.le_of_lt_succ l)).trans_lt h⟩

theorem sum_succ (x y : Surreal.{u}) {a : Ordinal.{u}}
    (e : alpha x ♯ alpha y = Order.succ a) :
    alpha (x+y) = alpha x ♯ alpha y ↔ deficit x + deficit y < 1 := by
  rw [sum_iff,deficit_sum,e,below_succ,emb_succ,sub_lt_iff_lt_add',add_lt_add_iff_right]

theorem translate_succ (x y : Surreal.{u}) {a : Ordinal.{u}}
    (e : alpha x = Order.succ a) :
    alpha (x+y) = alpha x ↔ deficit x - 1 < y ∧ y ≤ deficit x := by
  rw [cell,deficit,majorant,e,below_succ,le_sub_iff_add_le',and_comm]
  rw [emb_succ,sub_right_comm,_root_.add_sub_cancel_right,sub_lt_iff_lt_add']

/-- A final block satisfies H + T = H ♯ T. This works for every such
block, even without indecomposability. -/
theorem final_cofinal {H T : Ordinal.{u}} (e : H + T = H ♯ T)
    (pos : 0 < T) {g : Ordinal.{u}} (hg : g < H ♯ T) :
    ∃ i < T, g ≤ H ♯ i := by
  by_cases l : g < H
  · exact ⟨0,pos,l.le.trans le_self_nadd⟩
  have p := Ordinal.add_sub_cancel_of_le (le_of_not_gt l)
  refine ⟨g - H,?_,p.symm.le.trans (add_le_nadd _ _)⟩
  by_contra! bad
  exact hg.not_le (e.ge.trans ((add_le_add_left bad H).trans_eq p))

theorem final_test (x y : Surreal.{u}) {H T : Ordinal.{u}}
    (pos : 0 < T) (ordinary : alpha x ♯ alpha y = H + T)
    (natural : alpha x ♯ alpha y = H ♯ T) :
    alpha (x+y) = alpha x ♯ alpha y ↔
    ∀ i < T, deficit x + deficit y < ι T - ι i := by
  rw [sum_deficit_iff,natural]
  have eq (i : Ordinal.{u}) : ι (H ♯ T) - ι (H ♯ i) = ι T - ι i := by
    rw [emb_add,emb_add,add_sub_add_left_eq_sub]
  constructor
  · intro h i hi
    rw [← eq]
    exact h _ (nadd_lt_nadd_left hi H)
  · intro h g hg
    obtain ⟨i,hi,l⟩ := final_cofinal (ordinary.symm.trans natural) pos hg
    exact (h i hi).trans_le ((eq i).ge.trans (sub_le_sub_left (toSurreal.monotone l) _))

open Dissertation.B045

/-- Peel one leading power at a time, as in B047.decompose. The last
copy of a power is retained. Both additions agree throughout its block. -/
theorem last_power (a : Ordinal.{u}) (ha : 0 < a) :
    ∃ H d : Ordinal.{u}, a = H + omega0 ^ d ∧ ∀ i ≤ omega0 ^ d, H + i = H ♯ i := by
  induction a using Ordinal.induction with
  | h a ih =>
    let k := omega0 ^ log omega0 a
    have hk : k ≠ 0 := (opow_pos _ omega0_pos).ne'
    rcases (opow_log_le_self omega0 ha.ne').eq_or_lt with e|l
    · exact ⟨0,log omega0 a,by rw [zero_add,e],fun i _ => by rw [zero_add,zero_nadd]⟩
    have fin : a / k < omega0 := div_opow_log_lt a one_lt_omega0
    have inc : a < k + a := by
      obtain ⟨n,hn⟩ := lt_omega0.mp fin
      have eq : k + a = k * Order.succ (a/k) + a%k := by
        conv => lhs; rhs; rw [← div_add_mod a k]
        have e : Order.succ (a/k) = 1 + a/k := by
          rw [hn,Order.succ_eq_add_one,← Nat.cast_one,← Nat.cast_add,← Nat.cast_add,Nat.add_comm]
        rw [← add_assoc,e,mul_add,mul_one]
      rw [eq]
      exact ((div_lt hk).mp (Order.lt_succ _)).trans_le (Ordinal.le_add_right _ _)
    let r := a - k
    have hr : r < a := (sub_lt_of_le l.le).mpr inc
    have eq : k + r = a := Ordinal.add_sub_cancel_of_le l.le
    have pos : 0 < r := by
      by_contra! h
      rw [h.antisymm (Ordinal.zero_le _),add_zero] at eq
      exact l.ne eq
    have step (b : Ordinal.{u}) (hb : b ≤ r) : k + b = k ♯ b := by
      refine le_antisymm (add_le_nadd _ _) ((block_bound hk (principal_natural _) k b).trans ?_)
      obtain ⟨n,hn⟩ := lt_omega0.mp ((div_le_left (hb.trans hr.le) k).trans_lt fin)
      unfold block
      rw [mod_eq_zero_of_dvd (dvd_refl k),zero_nadd,hn,nadd_nat,mul_add,
        div_mul_cancel hk (dvd_refl k),← hn,add_assoc,div_add_mod]
    obtain ⟨H,d,e,t⟩ := ih _ hr pos
    refine ⟨k + H,d,by rw [add_assoc,← e,eq],fun i hi => ?_⟩
    rw [add_assoc,step _ ((add_le_add_left hi H).trans_eq e.symm),
      step H (e.symm ▸ Ordinal.le_add_right _ _),t i hi,nadd_assoc]

theorem cantor_test (x y : Surreal.{u}) (h : 0 < alpha x ♯ alpha y) :
    ∃ H d : Ordinal.{u}, alpha x ♯ alpha y = H + omega0 ^ d ∧
      (alpha (x+y) = alpha x ♯ alpha y ↔
       ∀ i < omega0 ^ d, deficit x + deficit y < ι (omega0 ^ d) - ι i) := by
  obtain ⟨H,d,e,t⟩ := last_power _ h
  exact ⟨H,d,e,final_test x y (opow_pos _ omega0_pos) e (e.trans (t _ le_rfl))⟩

end Dissertation.SurdReview
