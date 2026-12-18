import SurrealAnalysis.Pairs.OrdinalBound
import Mathlib.SetTheory.Cardinal.Arithmetic

noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B047 Dissertation.B045.Scale Ordinal Order
open scoped NaturalOps Cardinal
variable {x y : Surreal.{u}} {a b c : Ordinal.{u}} {κ : Cardinal.{u}}

theorem grid_card (h : grid a b c) : c.card ≤ a.card * b.card := by
  obtain ⟨f,g,t,p⟩ := h
  let r := typein (α := c.toType) (· < ·)
  let ix (d : Ordinal.{u}) (j : Ordinal.{u}) (hj : j < d) :=
    enum (α := d.toType) (· < ·) ⟨j,by rwa [type_toType]⟩
  have ixinj (d : Ordinal.{u}) {j k} {hj : j < d} {hk : k < d}
      (u : ix d j hj = ix d k hk) : j = k :=
    congrArg Subtype.val ((enum (α := d.toType) (· < ·)).injective u)
  let v : c.toType → a.toType × b.toType := fun i =>
    (ix a (f (r i)) (t _ (typein_lt_self i)).1,ix b (g (r i)) (t _ (typein_lt_self i)).2)
  have inj : Function.Injective v := by
    intro i j eq
    have u : f (r i) = f (r j) := ixinj a (hj := (t _ (typein_lt_self i)).1) (hk := (t _ (typein_lt_self j)).1) (congrArg Prod.fst eq)
    have w : g (r i) = g (r j) := ixinj b (hj := (t _ (typein_lt_self i)).2) (hk := (t _ (typein_lt_self j)).2) (congrArg Prod.snd eq)
    apply typein_injective (α := c.toType) (· < ·)
    exact le_antisymm (le_of_not_gt fun z => (p _ _ z (typein_lt_self i)).elim
      (fun k => k.ne u.symm) (fun k => k.ne w.symm))
      (le_of_not_gt fun z => (p _ _ z (typein_lt_self j)).elim
        (fun k => k.ne u) (fun k => k.ne w))
  simpa using Cardinal.mk_le_of_injective inj

theorem plus_card (k : ℵ₀ ≤ κ) (s : a.card ≤ κ) (t : b.card ≤ κ) :
    (a+b).card ≤ κ := by
  rw [card_add];exact (add_le_add s t).trans_eq (Cardinal.add_eq_self k)

theorem times_card (k : ℵ₀ ≤ κ) (s : a.card ≤ κ) (t : b.card ≤ κ) :
    a.card * b.card ≤ κ := by
  exact (mul_le_mul' s t).trans_eq (Cardinal.mul_eq_self k)

theorem natural_card (k : ℵ₀ ≤ κ) (s : a.card ≤ κ) (t : b.card ≤ κ) :
    (a ♯ b).card ≤ κ := by
  rw [Cardinal.card_le_iff] at s t ⊢
  rcases principal_add_iff_zero_or_omega0_opow.mp
    (Cardinal.principal_add_ord (k.trans (le_succ κ))) with h|⟨d,r⟩
  · rw [h] at s;exact ((Ordinal.zero_le _).not_lt s).elim
  rw [← r] at s t ⊢
  exact principal_natural d s t

theorem cardinal_bound (k : ℵ₀ ≤ κ) (s : (phi x).card ≤ κ) (t : (phi y).card ≤ κ) :
    (phi (x*y)).card ≤ κ := by
  have m : omega0.card ≤ κ := by rwa [card_omega0]
  have u : (mainPart x).card ≤ κ := (card_le_card (inf_le _)).trans s
  have v : (mainPart y).card ≤ κ := (card_le_card (inf_le _)).trans t
  have r := (card_le_card (support_lt x).le).trans (plus_card k u m)
  have l := (card_le_card (support_lt y).le).trans (plus_card k v m)
  have f := (grid_card (product_grid x y)).trans (times_card k r l)
  refine (card_le_card (coarse x y).le).trans ?_
  rw [card_mul]
  apply times_card k (plus_card k (natural_card k u v) m)
  rw [← Ordinal.add_one_eq_succ]
  exact plus_card k f ((card_le_card one_lt_omega0.le).trans m)
end Dissertation.B046
