import SurrealAnalysis.Nested.P2NestedWitness

/-! Explicit specialization to any strictly increasing exponential mapping
the purely infinite numbers onto the monomials. The existence of the
specified exponential is separate from this implication. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested
open Scale (coeff active)
open scoped Classical

structure ExpData (E : Surreal.{u} → Surreal.{u}) : Prop where
  increasing : StrictMono E
  zero : E 0 = 1
  monomials : ∀ y, (∃ x, PurelyInfinite x ∧ E x = y) ↔ ∃ e : Scale.{u}, e.val = y

variable {E : Surreal.{u} → Surreal.{u}} {x y a b : Surreal.{u}}

namespace ExpData
variable (p : ExpData E)

def logScale (p : ExpData E) (e : Scale.{u}) :=
  ((p.monomials _).mpr ⟨e,rfl⟩).choose

theorem log_pure (e : Scale.{u}) : PurelyInfinite (p.logScale e) :=
  ((p.monomials _).mpr ⟨e,rfl⟩).choose_spec.1

theorem exp_log (e : Scale.{u}) : E (p.logScale e) = e.val :=
  ((p.monomials _).mpr ⟨e,rfl⟩).choose_spec.2

theorem log_injective : Function.Injective p.logScale := by
  intro e d h
  apply Scale.ext_val
  rw [← p.exp_log e,← p.exp_log d,h]

theorem log_unit : p.logScale unitScale = 0 :=
  p.increasing.injective ((p.exp_log _).trans (unit_val.trans p.zero.symm))

theorem log_lt (d e : Scale.{u}) : p.logScale d < p.logScale e ↔ d.val < e.val := by
  rw [← p.increasing.lt_iff_lt,p.exp_log,p.exp_log]

include p in
/-- The unique Conway enumeration, reindexed by the logarithms of its
monomials. The inner pure exponent is determined by injectivity of E. -/
theorem ressayre (x : Surreal.{u}) :
    ∃! f : Set.Iio (nu x) → Surreal.{u},
      StrictAnti f ∧ ∀ i, PurelyInfinite (f i) ∧ E (f i) = omegaMap ((form x).exponent i) := by
  refine ⟨fun i => p.logScale ((form x).scale i),⟨?_,?_⟩,?_⟩
  · exact fun i j h => (p.log_lt _ _).mpr (((form x).reverse i j).mpr h)
  · exact fun i => ⟨p.log_pure _,(p.exp_log _).trans ((form x).index_value i)⟩
  · intro f g
    exact funext fun i => p.increasing.injective
      ((g.2 i).2.trans (((form x).index_value i).symm.trans (p.exp_log _).symm))

end ExpData

/-- Every component precedes every subsequent component in the support
order. In particular the relation is vacuous for an empty support. -/
def Standard (n : ℕ) (f : Fin n → Surreal.{u}) :=
  ∀ i j, i < j → Selectors.Before (f i) (f j)


theorem multiple_support (e : Scale.{u}) {r : ℝ} (h : r ≠ 0) :
    active (e.val * real r) = {e} := by
  rw [← pure_eq]
  ext d
  constructor
  · exact fun a => (pure_active a).symm
  · rintro rfl
    apply (Scale.nonzero_iff _).mp
    rwa [pure_coeff,if_pos rfl]

theorem standard_pair (e : Scale.{u}) {r : ℝ} (h : r ≠ 0) :
    Selectors.Before x (e.val * real r) ↔ Higher x e := by
  unfold Selectors.Before
  rw [multiple_support _ h]
  simp [Higher]

theorem standard_tail (e : Scale.{u}) {r : ℝ} (h : r ≠ 0) :
    Selectors.Before (e.val * real r) x ↔ Lower x e := by
  unfold Selectors.Before
  rw [multiple_support _ h]
  simp [Lower]

def expLevel (E : Surreal.{u} → Surreal.{u}) : ℕ → Surreal.{u} → Surreal.{u} → Prop
  | 0, x, y => Truncation x y
  | n+1, x, y => ∃ a b r z w, (PurelyInfinite a ∧ a ≠ 0) ∧ (PurelyInfinite b ∧ b ≠ 0) ∧
      r ≠ (0 : ℝ) ∧ Selectors.Before z (E a * real (sgn r)) ∧
      Selectors.Before z (E b * real r) ∧ Selectors.Before (E b * real r) w ∧
      x = z + E a * real (sgn r) ∧ y = z + E b * real r + w ∧ expLevel E n a b

def expRelated (E : Surreal.{u} → Surreal.{u}) (x y : Surreal.{u}) :=
  ∃ n, expLevel E n x y

variable (p : ExpData E)

theorem exp_level_iff (n : ℕ) :
    expLevel E n x y ↔ level p.logScale n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨a,b,r,z,w,pa,pb,h,u,v,l,f,g,m⟩
      obtain ⟨d,hd⟩ := (p.monomials _).mp ⟨a,pa.1,rfl⟩
      obtain ⟨e,he⟩ := (p.monomials _).mp ⟨b,pb.1,rfl⟩
      have ld := p.increasing.injective ((p.exp_log d).trans hd)
      have le := p.increasing.injective ((p.exp_log e).trans he)
      rw [← hd] at u f
      rw [← he] at v l g
      have k : sgn r ≠ 0 := by unfold sgn; split <;> simp
      rw [level]
      refine ⟨d,e,r,ld.symm ▸ pa,le.symm ▸ pb,h,
        ⟨z,w,(standard_pair _ k).mp u,(standard_pair _ h).mp v,(standard_tail _ h).mp l,f,g⟩,?_⟩
      rw [ld,le]
      exact ih.mp m
    · rintro ⟨d,e,r,pa,pb,h,⟨z,w,u,v,l,f,g⟩,m⟩
      have k : sgn r ≠ 0 := by unfold sgn; split <;> simp
      rw [expLevel]
      refine ⟨_,_,r,z,w,pa,pb,h,?_,?_,?_,?_,?_,ih.mpr m⟩ <;> rw [p.exp_log]
      · exact (standard_pair _ k).mpr u
      · exact (standard_pair _ h).mpr v
      · exact (standard_tail _ h).mpr l
      · exact f
      · exact g

theorem exp_related_eq : expRelated E = (rows p.logScale).Rel := by
  funext x y
  exact propext (exists_congr fun n => (exp_level_iff p n).trans (level_iff p.log_injective n))

include p in
theorem theorem_eight :
    IsPartialOrder {x : Surreal.{u} // x ≠ 0} (fun a b => expRelated E a.val b.val) := by
  rw [exp_related_eq p]
  exact nonzero_order p.log_injective

include p in
theorem rank_real {f : Surreal.{u} → Ordinal.{u}}
    (h : GeneralRank.IsRank (GeneralRank.Strict (expRelated E)) f) (r : ℝ) : f (real r) = 0 := by
  rw [exp_related_eq p] at h
  exact real_rank p.log_injective p.log_unit h r

end Dissertation.Phase2.Truncations
