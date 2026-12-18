import SurrealAnalysis.NestedRank.Prefixes

/-! A sufficient condition applicable to both the step and sign.
Use the normal form of the target to identify its real term. -/
noncomputable section
universe u
namespace Dissertation.GeneralRank
open Ordinal Dissertation.Selectors Dissertation.B045 Dissertation.B045.Address
open Dissertation.B045.Scale Dissertation.B047 Dissertation.B049 Dissertation.SurdReview
open Dissertation.CutReview (om_zero)
open Dissertation.B060 (length le_length)
open scoped Classical
local notation "ι" => Ordinal.toSurreal
variable {x y : Surreal.{u}} {g : Surreal.{u} → Surreal.{u}}

theorem positive_prefix (p : 0 < x) (h : (word x).Prefix (word y)) : 0 < y := by
  have l : 0 < alpha x := toSurreal.lt_iff_lt.mp (by rw [emb_zero]; exact p.trans_le (major x))
  have m := h.2 0 (l.trans_le (least (le_length x)))
  have plus : Plus y 0 := by
    have k : (word y).plus 0 = true := by
      rw [← m]
      simpa only [word,decide_eq_true_eq] using (initial_run x).1 0 l
    simpa only [word,decide_eq_true_eq] using k
  by_contra! bad
  have a : alpha y = 0 := (least (by rw [emb_zero]; exact bad)).antisymm (Ordinal.zero_le _)
  exact (initial_run y).2 (a.symm ▸ plus)

def UnitMap (g : Surreal.{u} → Surreal.{u}) :=
  ∀ ⦃a b⦄, Dissertation.Selectors.Pure a → Dissertation.Selectors.Pure b → Ordinary a b →
    g a = g b ∧ (g b = 0 ∨ g b = 1 ∨ g b = -1)

theorem step_sign_unit : UnitMap step.{u} ∧ UnitMap sign.{u} := by
  have test : ∀ ⦃a b : Surreal.{u}⦄, Dissertation.Selectors.Pure a → Ordinary a b →
      (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
    intro a b pa cut
    have p := ordinary_prefix cut
    rcases lt_or_gt_of_ne pa.1 with n | l
    · exact Or.inr ⟨n,neg_pos.mp (positive_prefix (neg_pos.mpr n) (reverse_prefix p))⟩
    · exact Or.inl ⟨l,positive_prefix l p⟩
  constructor <;> intro a b pa _ cut <;> rcases test pa cut with ⟨l,r⟩ | ⟨l,r⟩
  all_goals simp [step,sign,l,r,not_lt.mpr l.le,not_lt.mpr r.le]

/-- Standard sum with a real middle block. On deletion of an empty
middle block the remaining nonzero blocks must still be separated.
The real coefficient and the two outer sums are read from the target. -/
def RealBlock (z t y : Surreal.{u}) :=
  (t = 0 ∧ Ordinary z y) ∨
  ∃ e ∈ active y, power e = 0 ∧ z = head y e ∧ t = term y e

/-- A permissive version of the successor test. The factor r may be
any nonzero surreal satisfying the real-block test on the target.
The source sum need not be checked for standard form. -/
def Level (g : Surreal.{u} → Surreal.{u}) : ℕ → Surreal.{u} → Surreal.{u} → Prop
  | 0 => Ordinary
  | n+1 => fun x y => ∃ a b z r, Dissertation.Selectors.Pure a ∧ Dissertation.Selectors.Pure b ∧ Level g n a b ∧ r ≠ 0 ∧
      x = z + sign r * g a ∧ RealBlock z (r * g b) y

def UnitRelation (g : Surreal.{u} → Surreal.{u}) (x y : Surreal.{u}) :=
  ∃ n, Level g n x y

theorem unit_orient {r c : Surreal.{u}} (hr : r ≠ 0)
    (hc : c = 0 ∨ c = 1 ∨ c = -1) (nz : r * c ≠ 0) :
    sign r * c = orient (r*c) 1 := by
  rcases hc with rfl | rfl | rfl
  · exact (nz (mul_zero r)).elim
  · simp [sign,orient]
  · rcases lt_or_gt_of_ne hr with l | l
    all_goals simp [sign,orient,l,not_lt.mpr l.le]

theorem level_cases (hg : UnitMap g) {n : ℕ} (h : Level g n x y) :
    Ordinary x y ∨ ∃ e ∈ active y, power e = 0 ∧ x = Scale.point y e e := by
  induction n generalizing x y with
  | zero => exact Or.inl h
  | succ n ih =>
    obtain ⟨a,b,z,r,pa,pb,rel,nz,rfl,block⟩ := h
    have cut : Ordinary a b := by
      rcases ih rel with l | ⟨e,m,v,_⟩
      · exact l
      · exact ((pb.2 e m).ne v.symm).elim
    obtain ⟨same,range⟩ := hg pa pb cut
    rw [same]
    rcases block with ⟨zero,pre⟩ | ⟨e,m,v,rfl,t⟩
    · have z' := (mul_eq_zero.mp zero).resolve_left nz
      rw [z',mul_zero,add_zero]
      exact Or.inl pre
    · refine Or.inr ⟨e,m,v,?_⟩
      have unit : e.val = 1 := by rw [← scale_value,v,om_zero]
      have a' : r * g b ≠ 0 := t.symm ▸ (show term y e ≠ 0 from m)
      unfold Scale.point
      rw [unit_orient nz range a',t,unit]

theorem unit_rank (hg : UnitMap g) {R : Surreal.{u} → Surreal.{u} → Prop}
    (incl : ∀ ⦃x y⦄, Strict R x y → UnitRelation g x y) :
    ∃! f : Surreal.{u} → Ordinal.{u}, IsRank (Strict R) f := by
  apply covered_rank
  intro x y r
  obtain ⟨_,l⟩ := incl r
  rcases level_cases hg l with pre | ⟨e,m,_,eq⟩
  · exact Or.inl pre
  · exact Or.inr ⟨e,m,eq⟩

theorem step_sign_rank :
    (∃! f : Surreal.{u} → Ordinal.{u}, IsRank (Strict (UnitRelation step)) f) ∧
    (∃! f : Surreal.{u} → Ordinal.{u}, IsRank (Strict (UnitRelation sign)) f) :=
  ⟨unit_rank step_sign_unit.1 (fun _ _ h => h.2.2.1),
    unit_rank step_sign_unit.2 (fun _ _ h => h.2.2.1)⟩

end Dissertation.GeneralRank
