import SurrealAnalysis.NormalForms.P2CuestaNthRoot
import SurrealAnalysis.Exponential.P2ExpOnto

/-! A partial square root by finite rational expressions in the input
and recursive values at positive options. Strict tests omit equality. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.RootCut
open Dissertation.B025 Dissertation.SurdReview Cuesta Cuesta.Ehrlich Arithmetic Signs
open scoped Dissertation.Phase2.Cuesta
open Exponential (Map)

def root (x : Surreal.{u}) := if h : 0 < x then (positive_root h (n := 2) (by decide)).choose else 0

variable {F : Subfield Surreal.{u}} {x y z : Surreal.{u}} {A B : Sides.{u}}

theorem spec (h : 0 < x) : 0 < root x ∧ root x ^ 2 = x := by
  rw [root,dif_pos h]
  exact (positive_root h (n := 2) (by decide)).choose_spec

def seeds (f : Map.{u}) (x : Surreal) (A : Sides) :=
  insert x (f '' {t ∈ A.L ∪ A.R | 0 < t})

theorem small_seeds (f : Map.{u}) (x : Surreal) (A : Sides)
    [Small.{u} A.L] [Small.{u} A.R] : Small.{u} (seeds f x A) := by
  have : Small.{u} {t ∈ A.L ∪ A.R | 0 < t} :=
    small_subset (s := A.L ∪ A.R) (fun _ h => h.1)
  unfold seeds
  infer_instance

def field (x : Surreal.{u}) (A : Sides) := Subfield.closure (seeds root x A)

theorem small_field_terms (x : Surreal.{u}) (A : Sides) [Small.{u} A.L] [Small.{u} A.R] :
    Small.{u} (field x A) := by
  have := small_seeds root x A
  obtain ⟨K,sm,h,_⟩ := small_field (seeds root x A)
  exact small_subset (s := (K : Set Surreal)) (show (field x A : Set Surreal) ⊆ K from
    Subfield.closure_le.mpr h)

def banks (F : Subfield Surreal.{u}) (x : Surreal) : Sides.{u} :=
  ⟨{a ∈ F | a ≤ 0 ∨ a^2 < x},{a ∈ F | 0 < a ∧ x < a^2}⟩

theorem side (p : 0 < x) (a : Surreal.{u}) :
    (a < root x ↔ a ≤ 0 ∨ a^2 < x) ∧ (root x < a ↔ 0 < a ∧ x < a^2) := by
  obtain ⟨u,v⟩ := spec p
  rcases le_or_gt a 0 with h|h
  · exact ⟨iff_of_true (h.trans_lt u) (.inl h),iff_of_false
      (not_lt.mpr (h.trans u.le)) (fun k => h.not_lt k.1)⟩
  generalize root x = b at v u ⊢
  rw [← v,or_iff_right h.not_le,and_iff_right h,pow_lt_pow_iff_left h.le u.le (by decide : 2 ≠ 0),
    pow_lt_pow_iff_left u.le h.le (by decide : 2 ≠ 0)]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem same (p : 0 < x) (h : Between (banks F x) z) (a : Surreal) (ha : a ∈ F) :
    (a < root x → a < z) ∧ (root x < a → z < a) :=
  ⟨fun l => h.1 _ ⟨ha,(side p a).1.mp l⟩,fun l => h.2 _ ⟨ha,(side p a).2.mp l⟩⟩

private theorem linear (p : 0 < x) (h : Between (banks F x) z)
    {a b : Surreal} (ha : a ∈ F) (hb : b ∈ F)
    (l : a * root x + b < 0) : a*z+b < 0 := by
  rcases lt_trichotomy a 0 with k|rfl|k
  · have s := (same p h _ (F.div_mem (F.neg_mem hb) ha)).1
    rw [div_lt_iff_of_neg k,div_lt_iff_of_neg k,mul_comm (root x)] at s
    linarith only [s (by linarith only [l])]
  · simpa using l
  have s := (same p h _ (F.div_mem (F.neg_mem hb) ha)).2
  rw [lt_div_iff₀ k,lt_div_iff₀ k,mul_comm (root x)] at s
  linarith only [s (by linarith only [l])]

theorem square_between (p : 0 < x) (m : x ∈ F) (h : Between (banks F x) z) :
    Between (product (banks F x) (banks F x) z z) x := by
  have y : Between (banks F x) (root x) :=
    ⟨fun a l => (side p a).1.mpr l.2,fun a r => (side p a).2.mpr r.2⟩
  have e := corner_between y y
  rw [← pow_two,(spec p).2] at e
  constructor
  · rintro _ ⟨a,b,g,rfl⟩
    have u := e.1 _ ⟨a,b,g,rfl⟩
    obtain ⟨ha,hb⟩ : a ∈ F ∧ b ∈ F := g.elim (fun v => ⟨v.1.1,v.2.1⟩) (fun v => ⟨v.1.1,v.2.1⟩)
    unfold Arithmetic.corner at u ⊢
    have t := linear p h (F.add_mem ha hb) (F.neg_mem (F.add_mem (F.mul_mem ha hb) m))
      (by linarith only [u])
    linarith only [t]
  rintro _ ⟨a,b,g,rfl⟩
  have u := e.2 _ ⟨a,b,g,rfl⟩
  obtain ⟨ha,hb⟩ : a ∈ F ∧ b ∈ F := g.elim (fun v => ⟨v.1.1,v.2.1⟩) (fun v => ⟨v.1.1,v.2.1⟩)
  unfold Arithmetic.corner at u ⊢
  have t := linear p h (F.neg_mem (F.add_mem ha hb)) (F.add_mem (F.mul_mem ha hb) m)
    (by linarith only [u])
  linarith only [t]

theorem uniform (p : 0 < x) (r : Presents A x) : Presents (banks (field x A) x) (root x) := by
  let F := field x A
  have y : Between (banks F x) (root x) :=
    ⟨fun a l => (side p a).1.mpr l.2,fun a k => (side p a).2.mpr k.2⟩
  obtain ⟨z,h,_⟩ := exists_value ⟨_,y⟩
  have v : 0 < z := h.1.1 0 ⟨F.zero_mem,.inl le_rfl⟩
  have eq : z*z = x := by
    have a := simplest (product_uniform h h) (square_between p
      (Subfield.subset_closure (Set.mem_insert _ _)) h.1)
    apply extends_antisymm a
    apply simplest r
    rw [← pow_two]
    constructor
    · intro b l
      rcases le_or_gt b 0 with k|k
      · exact k.trans_lt (pow_pos v _)
      have m : root b ∈ F := Subfield.subset_closure (.inr ⟨_,⟨.inl l,k⟩,rfl⟩)
      have g := h.1.1 _ ⟨m,.inr ((spec k).2.trans_lt (r.1.1 _ l))⟩
      exact (spec k).2.symm.trans_lt (pow_lt_pow_left g (spec k).1.le (by decide))
    intro b l
    have k := p.trans (r.1.2 _ l)
    have m : root b ∈ F := Subfield.subset_closure (.inr ⟨_,⟨.inr l,k⟩,rfl⟩)
    have g := h.1.2 _ ⟨m,(spec k).1,(r.1.2 _ l).trans_eq (spec k).2.symm⟩
    exact (pow_lt_pow_left g v.le (by decide : 2 ≠ 0)).trans_eq (spec k).2
  have w : z = root x := by
    nlinarith only [eq,v,(spec p).1,(spec p).2]
  exact w ▸ h

end Dissertation.Phase2.Compounds.RootCut
