import SurrealAnalysis.NormalForms.P2Summable
import SurrealAnalysis.Pairs.PowerAdd
import SurrealAnalysis.Pairs.Sumset

/-! §2.6. Use actual surreal exponents, with zero coefficients
off the support. Every small reverse well-ordered set occurs. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Measures
open Dissertation.B045 Dissertation.B047 Dissertation.Phase2.NormalForm Ordinal
open Scale (active coeff)
open scoped NaturalOps Classical

def exponent : Scale.{u} ≃ Surreal.{u} :=
  Equiv.ofBijective power ⟨fun _ _ h => Scale.ext_val
    (le_antisymm (power_le.mp h.le) (power_le.mp h.ge)),onto⟩

theorem increasing {e f : Scale.{u}} :
    exponent e < exponent f ↔ e.val < f.val := power_lt

theorem decreasing {a b : Surreal.{u}} :
    (exponent.symm a).val < (exponent.symm b).val ↔ a < b := by
  rw [← increasing,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def c (x a : Surreal.{u}) := coeff x (exponent.symm a)

def S (x : Surreal.{u}) := {a | exponent.symm a ∈ active x}

theorem in_support {x a : Surreal.{u}} : a ∈ S x ↔ c x a ≠ 0 :=
  (Scale.nonzero_iff _).symm

theorem mem_S {x : Surreal.{u}} {e : Scale.{u}} : exponent e ∈ S x ↔ e ∈ active x := by
  simp only [S,Set.mem_setOf_eq,Equiv.symm_apply_apply]

def scaleMap (x : Surreal.{u}) : S x ≃ active x where
  toFun a := ⟨exponent.symm a.val,a.property⟩
  invFun a := ⟨exponent a.val,mem_S.mpr a.property⟩
  left_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)
  right_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)

instance smallS (x : Surreal.{u}) : Small.{u} (S x) := by
  letI := Scale.small_support x
  exact small_of_injective (scaleMap x).injective

def enumS (x : Surreal.{u}) : (fun a b : S x => a > b) ≃r
    (fun i j : Set.Iio (nu x) => i < j) :=
  RelIso.trans (s := precedes x)
    { toEquiv := scaleMap x
      map_rel_iff' := decreasing } (supportIso x)

theorem wellS (x : Surreal.{u}) : (S x).WellFoundedOn (· > ·) :=
  ((enumS x).trans (enumIsoToType _).toRelIsoLT).toRelEmbedding.isWellOrder.wf

theorem realize_set (X : Set Surreal.{u}) [Small.{u} X] (h : X.WellFoundedOn (· > ·)) :
    ∃ x, S x = X := by
  let f (e : Scale.{u}) : ℝ := if exponent e ∈ X then 1 else 0
  have m (e) : e ∈ Function.support f ↔ exponent e ∈ X := by simp [Function.mem_support,f]
  let g (e : Function.support f) : X := ⟨exponent e.val,(m _).mp e.property⟩
  haveI : Small.{u} (Function.support f) := small_of_injective
    (show Function.Injective g from fun _ _ t => Subtype.ext
      (exponent.injective (congrArg Subtype.val t)))
  have w : (Function.support f).WellFoundedOn earlier :=
    Subrelation.wf (fun l => increasing.mpr l) (InvImage.wf g h)
  obtain ⟨x,hx,_⟩ := Summation.realize f w
  refine ⟨x,?_⟩
  ext a
  rw [in_support,c,hx]
  exact (m _).trans (by rw [Equiv.apply_symm_apply])

/-- A decreasing enumeration by exactly the ordinals below α. -/
def HasType (X : Set Surreal.{u}) (α : Ordinal.{u}) :=
  Nonempty ((fun a b : X => a > b) ≃r (fun i j : Set.Iio α => i < j))

theorem support_type_iff {X : Set Surreal.{u}} {α : Ordinal.{u}} :
    HasType X α ↔ ∃ x, S x = X ∧ nu x = α := by
  constructor
  · rintro ⟨f⟩
    haveI : Small.{u} X := small_of_injective f.injective
    obtain ⟨x,rfl⟩ := realize_set X ((f.trans (enumIsoToType _).toRelIsoLT).toRelEmbedding.isWellOrder.wf)
    let e := ((enumIsoToType _).toRelIsoLT.symm.trans (enumS x).symm).trans
      (f.trans (enumIsoToType _).toRelIsoLT)
    have k := e.ordinal_lift_type_eq
    simp only [type_toType,lift_id] at k
    exact ⟨x,rfl,k⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨enumS x⟩

/-- Lemma A, with arbitrary sets and no disjointness assumption. -/
theorem merged {X Y : Set Surreal.{u}} {α β : Ordinal.{u}}
    (h : HasType X α) (g : HasType Y β) :
    ∃ γ, HasType (X ∪ Y) γ ∧ γ ≤ α ♯ β := by
  obtain ⟨x,rfl,rfl⟩ := support_type_iff.mp h
  obtain ⟨y,rfl,rfl⟩ := support_type_iff.mp g
  obtain ⟨z,eq⟩ := realize_set _ ((wellS x).union (wellS y))
  refine ⟨nu z,support_type_iff.mpr ⟨z,eq,rfl⟩,
    Scan.merge (supportScan x) (supportScan y) (supportScan z) ?_⟩
  intro e he
  have m := mem_S.mpr he
  rw [eq] at m
  exact m.imp mem_S.mp mem_S.mp

end Dissertation.Phase2.Measures
