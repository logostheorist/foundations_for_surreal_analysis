import SurrealAnalysis.Nested.P2NestedExp

/-! The Ressayre maximum and both valuation identities on their precise
nonzero domains. The additive identity for the logarithmic maximum requires
the exponential multiplication law on purely infinite inputs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations.ExpData
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.CutReview (om_strict)
open Scale (coeff active)
open scoped Classical
variable {E : Surreal.{u} → Surreal.{u}} (p : ExpData E) {x y : Surreal.{u}}

def shift (p : ExpData E) (a : Surreal.{u}) := p.logScale (onto a).choose

theorem shift_pure (a : Surreal.{u}) : PurelyInfinite (p.shift a) := p.log_pure _

theorem shift_exp (a : Surreal.{u}) : E (p.shift a) = omegaMap a := p.exp_log _

theorem shift_mono : StrictMono p.shift := by
  intro a b h
  apply p.increasing.lt_iff_lt.mp
  rw [p.shift_exp,p.shift_exp]
  exact om_strict h

theorem shift_range : Set.range p.shift = {x | PurelyInfinite x} := by
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    exact p.shift_pure _
  intro h
  obtain ⟨e,b⟩ := (p.monomials _).mp ⟨z,h,rfl⟩
  exact ⟨power e,p.increasing.injective ((p.shift_exp _).trans ((scale_value _).trans b))⟩

def ell (p : ExpData E) (x : Surreal.{u}) (_ : x ≠ 0) := p.shift (ind x)

theorem maximum (n : x ≠ 0) :
    IsGreatest {a | PurelyInfinite a ∧ E a ∈ support x} (p.ell x n) := by
  obtain ⟨h,u⟩ := leading_scale n
  refine ⟨⟨p.shift_pure _,?_⟩,?_⟩
  · rw [ell,p.shift_exp]
    exact h
  · intro a ha
    apply p.increasing.le_iff_le.mp
    rw [ell,p.shift_exp]
    exact u ha.2

theorem realized (a : Surreal.{u}) (h : PurelyInfinite a) :
    ∃ x, ∃ n : x ≠ 0, p.ell x n = a := by
  obtain ⟨t,rfl⟩ := (show a ∈ Set.range p.shift from p.shift_range.symm ▸ h)
  exact ⟨omegaMap t,(omega_pos _).ne',congrArg p.shift (ind_omega t)⟩

theorem ell_add (nx : x ≠ 0) (ny : y ≠ 0) (nz : x+y ≠ 0) :
    p.ell (x+y) nz ≤ max (p.ell x nx) (p.ell y ny) := by
  unfold ell
  rw [← p.shift_mono.monotone.map_max]
  exact p.shift_mono.monotone (ind_add nx ny nz)

def MultiplicativeOnJ (E : Surreal.{u} → Surreal.{u}) :=
  ∀ a b, PurelyInfinite a → PurelyInfinite b → E (a+b) = E a * E b

theorem shift_add (h : MultiplicativeOnJ E) (a b : Surreal.{u}) :
    p.shift (a+b) = p.shift a + p.shift b := by
  apply p.increasing.injective
  rw [h _ _ (p.shift_pure _) (p.shift_pure _),p.shift_exp,p.shift_exp,p.shift_exp,omega_add]

theorem ell_mul (h : MultiplicativeOnJ E) (nx : x ≠ 0) (ny : y ≠ 0) :
    p.ell (x*y) (mul_ne_zero nx ny) = p.ell x nx + p.ell y ny := by
  unfold ell
  rw [ind_mul nx ny,p.shift_add h]

def krull (p : ExpData E) (x : Surreal.{u}) : WithTop Surreal.{u} :=
  if n : x = 0 then ⊤ else ↑(-p.ell x n)

theorem krull_laws (h : MultiplicativeOnJ E) (x y : Surreal.{u}) :
    p.krull 0 = ⊤ ∧ p.krull 1 = 0 ∧ p.krull (x*y) = p.krull x + p.krull y ∧
      min (p.krull x) (p.krull y) ≤ p.krull (x+y) := by
  have u : p.shift 0 = 0 := by
    have e := p.shift_add h 0 0
    rw [add_zero] at e
    exact (add_left_cancel ((add_zero (p.shift 0)).trans e)).symm
  refine ⟨dif_pos rfl,by simp [krull,ell,ind_one,u],?_,?_⟩
  · by_cases hx : x = 0
    · simp [krull,hx]
    by_cases hy : y = 0
    · simp [krull,hy]
    rw [krull,krull,krull,dif_neg (mul_ne_zero hx hy),dif_neg hx,dif_neg hy,
      p.ell_mul h hx hy,neg_add,WithTop.coe_add]
  · by_cases hx : x = 0
    · simp [krull,hx]
    by_cases hy : y = 0
    · simp [krull,hy]
    by_cases nz : x+y = 0
    · simp [krull,nz]
    rw [krull,krull,krull,dif_neg hx,dif_neg hy,dif_neg nz,← WithTop.coe_min,WithTop.coe_le_coe,
      min_le_iff, neg_le_neg_iff, neg_le_neg_iff]
    exact le_max_iff.mp (p.ell_add hx hy nz)

end Dissertation.Phase2.Truncations.ExpData
