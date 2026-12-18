import SurrealAnalysis.BirthdayFields.P2SignPrincipal
import SurrealAnalysis.Ancestors.Generators

/-! Uniform inverse bound. Close a strict tree under the affine reciprocal
steps for shorter positive inputs. A trial cut exhausting the tree has its
value on the boundary birthday. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Facts
open Dissertation.B025 (SectionAt section_iff split_value)
open Dissertation.B060 (length length_zero length_neg)
open Dissertation.SurdReview
open Dissertation.Phase2.Cuesta
open Dissertation.Phase2.Arithmetic (product_uniform)
open Ordinal _root_.Order Cardinal

variable {T : Ordinal.{u}} {x : Surreal.{u}}

theorem inverse_from_tree (hx : 0 < x) (pos : 0 < T)
    (cl : Inverse.Closed x (prior T)) : length x⁻¹ ≤ T := by
  by_contra! l
  have s : SectionAt T (Inverse.trial x (prior T)) := by
    refine ⟨Inverse.trial_sep hx _,fun y => ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),?_⟩⟩
    intro h
    rcases lt_trichotomy (x*y) 1 with t|t|t
    · exact .inl ⟨h,t⟩
    · exact False.elim (l.not_le ((congrArg length (inv_eq_of_mul_eq_one_right t)).trans_le h.le))
    exact .inr ⟨h,t⟩
  obtain ⟨y,⟨q,v⟩,_⟩ := (section_iff T).mp s
  have p : Presents (Inverse.trial x (prior T)) y := v.symm ▸ split_value q.le
  have hy : 0 < y := p.1.1 _ ⟨show length 0 < T by rwa [length_zero],by simp⟩
  have w := product_uniform (canonical_presents x) p
  have g : x*y = 1 := positive_day_one (mul_pos hx hy)
    (w.2 1 (Inverse.product_brackets_one hx cl p.1))
  exact l.ne ((congrArg length (inv_eq_of_mul_eq_one_right g)).trans q).symm

theorem positive_inverse_bound (x : Surreal.{u}) (hx : 0 < x) :
    length x⁻¹ ≤ towerBound (succ (length x)) := by
  induction x using (InvImage.wf (@length.{u}) wellFounded_lt).induction with
  | h x ih =>
    let T := towerBound (succ (length x))
    have ox : length x < T := (strict_power _).trans_le (right_le_opow _ one_lt_omega0)
    have o : length (1 : Surreal.{u}) < T := length_one.trans_lt (tower_one _)
    apply inverse_from_tree hx (zero_lt_one.trans (tower_one _))
    intro a h ha b hb
    have ta : length a⁻¹ < T := (ih a h ha).trans_lt (tower_mono (succ_lt_succ h))
    have tb : length b < T := hb
    have td : length (-(x*b)) < T := by rw [length_neg]; exact tower_mul ox tb
    refine ⟨b + a⁻¹ * (1 - x*b),tower_add tb (tower_mul ta ?_),?_⟩
    · rw [sub_eq_add_neg]; exact tower_add o td
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    ring

theorem inverse_bound (x : Surreal.{u}) : length x⁻¹ ≤ towerBound (succ (length x)) := by
  rcases lt_trichotomy x 0 with h|h|h
  · simpa only [inv_neg,length_neg] using positive_inverse_bound (-x) (neg_pos.mpr h)
  · rw [h,inv_zero,length_zero]; exact Ordinal.zero_le _
  exact positive_inverse_bound x h

theorem inverse_card (x : Surreal.{u}) :
    (length x⁻¹).card ≤ ℵ₀ * (length x).card := by
  by_cases h : x = 0
  · simp [h]
  rw [Cardinal.mul_eq_max_of_aleph0_le_left le_rfl
    (mt Ordinal.card_eq_zero.mp (mt length_eq_zero_iff.mp h))]
  have p := le_max_left ℵ₀ (length x).card
  exact (card_le_card (inverse_bound x)).trans
    (card_omega_power p _ (card_omega_power p _ (succ_small p (le_max_right _ _))))

theorem epsilon_limit (ht : omega0 ^ T = T) : T.IsLimit := by
  have p : 0 < T := (opow_pos _ omega0_pos).trans_eq ht
  exact ht ▸ isLimit_opow_left isLimit_omega0 p.ne'

theorem epsilon_tower (ht : omega0 ^ T = T) : towerBound T = T := by
  rw [towerBound,ht,ht]

theorem epsilon_inverse (ht : omega0 ^ T = T) (h : length x < T) : length x⁻¹ < T :=
  (inverse_bound _).trans_lt ((tower_mono ((epsilon_limit ht).succ_lt h)).trans_eq
    (epsilon_tower ht))

theorem epsilon_mul {y : Surreal.{u}} (ht : omega0 ^ T = T)
    (h : length x < T) (g : length y < T) : length (x*y) < T :=
  (tower_mul (h.trans_eq (epsilon_tower ht).symm)
    (g.trans_eq (epsilon_tower ht).symm)).trans_eq (epsilon_tower ht)

theorem fieldBounds (ht : omega0 ^ T = T) : FieldBounds T where
  mul := fun h g => epsilon_mul ht h g
  div := by
    intro a b z h g t e
    have k := epsilon_mul ht h (epsilon_inverse ht g)
    rwa [← e,mul_assoc,mul_inv_cancel₀ t,mul_one] at k

theorem fieldTrees : FieldTrees.{u} := fun a g => fieldBounds (height_fixed a g)

end Dissertation.Phase2.Signs.Facts
