import SurrealAnalysis.Nested.P2Truncations

/-! The level argument from B017 applied to actual coefficient rows.
The name of a scale in Ressayre form is the logarithm of its value.
The partial order proof works with any injective such labeling. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested
open Scale (coeff active)
open scoped Classical
variable {s t : Series.{u}} {x y : Surreal.{u}} {e d : Scale.{u}} {v i : Ordinal.{u}}

def row (L : Scale.{u} → Surreal.{u}) (s : Series.{u}) (i : Ordinal.{u}) :=
  if h : i < s.size then some (L (s.scale ⟨i,h⟩),s.scalar ⟨i,h⟩) else none

def rows (L : Scale.{u} → Surreal.{u}) : Forms Surreal.{u} Ordinal.{u} where
  term x := row L (form x)
  pureNZ a := PurelyInfinite a ∧ a ≠ 0

variable {L : Scale.{u} → Surreal.{u}}

theorem filled : row L s i ≠ none ↔ i < s.size := by
  unfold row
  split <;> simp [*]

theorem take_row (l : v ≤ s.size) (j : Ordinal.{u}) (k : j < v) :
    row L (take s v l) j = row L s j := by
  unfold row
  rw [dif_pos (show j < (take s v l).size from k),dif_pos (k.trans_le l)]
  rfl

theorem row_eq (inj : Function.Injective L) (a : v ≤ s.size) (b : v ≤ t.size)
    (h : ∀ j < v, row L s j = row L t j) : take s v a = take t v b := by
  have g (i : Set.Iio v) :
      s.exponent ⟨i.val,i.property.trans_le a⟩ = t.exponent ⟨i.val,i.property.trans_le b⟩ ∧
      s.scalar ⟨i.val,i.property.trans_le a⟩ = t.scalar ⟨i.val,i.property.trans_le b⟩ := by
    have p := h _ i.property
    unfold row at p
    rw [dif_pos (i.property.trans_le a),dif_pos (i.property.trans_le b)] at p
    obtain ⟨m,n⟩ := Prod.mk.inj (Option.some.inj p)
    exact ⟨(s.index_power _).symm.trans ((congrArg power (inj m)).trans (t.index_power _)),n⟩
  unfold take
  congr 1
  · exact funext fun i => (g i).1
  · exact funext fun i => (g i).2

theorem row_prefix (inj : Function.Injective L) :
    (rows L).Prefix x y ↔ Truncation x y := by
  constructor
  · intro h
    have k : (form x).size ≤ (form y).size := by
      by_contra! l
      have g := h _ (filled.mpr l) _ le_rfl
      exact (lt_irrefl (form y).size) (filled.mp (show row L (form y) (form y).size ≠ none from
        fun eq => (filled.mpr l : row L (form x) _ ≠ none) (g.trans eq)))
    have eq := row_eq inj le_rfl k (fun j l => h j (filled.mpr l) j le_rfl)
    have a := take_represents le_rfl (initial x)
    rw [eq] at a
    have b := take_represents k ((form y).initial_sum _)
    have t := NormalForm.unique_value a b
    rw [t]
    exact initial_trunc ((form y).initial_sum _) (initial y) k
  · intro h i hi j hj
    obtain ⟨l,m⟩ := truncation_iff_initial.mp h
    have k : j < nu x := hj.trans_lt (filled.mp hi)
    change row L (form x) j = row L (form y) j
    rw [form_take l m]
    exact take_row l _ k

theorem rows_ext (inj : Function.Injective L) (x y : Surreal.{u})
    (h : ∀ j, (rows L).term x j = (rows L).term y j) : x = y := by
  have a := (row_prefix inj).mp (show (rows L).Prefix x y from fun _ _ j _ => h j)
  have b := (row_prefix inj).mp (show (rows L).Prefix y x from fun _ _ j _ => (h j).symm)
  exact Signs.extends_antisymm (truncation_prefix a) (truncation_prefix b)

theorem row_order (inj : Function.Injective L) :
    IsPartialOrder Surreal.{u} (rows L).Rel where
  refl x := ⟨0,(rows L).level_refl x⟩
  trans _ _ _ := Forms.trans
  antisymm _ _ := Forms.rel_antisymm (rows_ext inj)

theorem nonzero_order (inj : Function.Injective L) :
    IsPartialOrder {x : Surreal.{u} // x ≠ 0} (fun a b => (rows L).Rel a.val b.val) where
  refl _ := (row_order inj).refl _
  trans _ _ _ := Forms.trans
  antisymm _ _ a b := Subtype.ext (Forms.rel_antisymm (rows_ext inj) a b)

theorem row_rank (h : GeneralRank.RespectsPrefixes (rows L).Rel) :
    ∃! f : Surreal.{u} → Ordinal.{u}, GeneralRank.IsRank (GeneralRank.Strict (rows L).Rel) f :=
  GeneralRank.prefix_rank h

/-- A real number has only its unit-scale coefficient. The logarithm
of the unit is 0, excluded by the positive-level clause. -/
theorem real_rigid (inj : Function.Injective L) (h : L unitScale = 0) {r : ℝ}
    (p : (rows L).Rel x (real r)) (ne : x ≠ 0) : x = real r := by
  obtain ⟨n,g⟩ := p
  cases n with
  | zero =>
    have f : (rows L).Prefix x (real r) := g
    obtain ⟨e,u⟩ := (row_prefix inj).mp f
    have l : e.val < unitScale.{u}.val := by
      by_contra k
      have a : e.weak.trunc (real r) = (0 : Surreal.{u}) := by
        apply Scale.coeff_injective
        funext d
        rw [Scale.weak_coeff,coeff_zero,real_coeff]
        split
        next b => exact if_neg (fun eq => k (b.trans_eq (eq.symm.trans unit_val.symm)))
        · rfl
      exact ne (u.symm.trans a)
    rw [← u]
    apply Scale.coeff_injective
    funext d
    rw [Scale.weak_coeff]
    split
    · rfl
    next k =>
      rw [real_coeff, if_neg (fun eq => k (l.trans_eq (unit_val.trans eq)))]
  | succ n =>
    obtain ⟨i,a,b,s,_,hb,_,_,_,_,w,_⟩ := g
    change row L (form (real r)) i = some (b,s) at w
    unfold row at w
    split at w
    next l =>
      have e := (Prod.mk.inj (Option.some.inj w)).1
      have k : unitScale = (form (real.{u} r)).scale ⟨i,l⟩ := by
        apply pure_active (r := r)
        apply (Scale.nonzero_iff _).mp
        change coeff (real r) ((form (real.{u} r)).scale ⟨i,l⟩) ≠ 0
        rw [(initial (real.{u} r)).at_index ⟨i,l⟩ l]
        exact (form _).nonzero _
      rw [← k,h] at e
      exact (hb.2 e.symm).elim
    next => contradiction

theorem real_rank (inj : Function.Injective L) (h : L unitScale = 0)
    {f : Surreal.{u} → Ordinal.{u}} (p : GeneralRank.IsRank (GeneralRank.Strict (rows L).Rel) f)
    (r : ℝ) : f (real r) = 0 :=
  GeneralRank.rank_zero p fun _ m => m.2.2.2 (real_rigid inj h m.2.2.1 m.1)

end Dissertation.Phase2.Truncations
