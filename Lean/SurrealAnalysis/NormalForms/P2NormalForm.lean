import SurrealAnalysis.Ordinals.OmegaMap
import SurrealAnalysis.NormalForms.Support

/-!
Conway normal form in the actual surreal quotient (§1 and §2.3).
Use the coefficient function of B045 as the meaning of a formal sum.
The length and exponents below are data, not prescribed in the definition
of being an expansion. Both are forced by the coefficient identity.
-/
noncomputable section
universe u
namespace Dissertation.Phase2.NormalForm
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Ordinal
open Scale (active coeff)
variable {x y : Surreal.{u}}

def precedes (x : Surreal.{u}) (a b : active x) := b.val.val < a.val.val

def position (x : Surreal.{u}) (a : active x) : Set.Iio (nu x) :=
  ⟨(supportScan x).before a.val,(supportScan x).inside _ a.property⟩

theorem position_lt (a b : active x) :
    position x a < position x b ↔ precedes x a b :=
  ⟨(supportScan x).ordered _ a.property _ b.property,
   (supportScan x).step _ _ a.property⟩

theorem position_bijective (x : Surreal.{u}) : Function.Bijective (position x) := by
  constructor
  · intro a b eq
    apply Subtype.ext
    apply Scale.ext_val
    rcases lt_trichotomy a.val.val b.val.val with h|h|h
    · exact ((position_lt b a |>.mpr h).ne eq.symm).elim
    · exact h
    · exact ((position_lt a b |>.mpr h).ne eq).elim
  · intro i
    obtain ⟨s,hs,e⟩ := (supportScan x).full i.val i.property
    exact ⟨⟨s,hs⟩,Subtype.ext e⟩

def supportIso (x : Surreal.{u}) :
    precedes x ≃r (fun a b : Set.Iio (nu x) => a < b) where
  toEquiv := Equiv.ofBijective (position x) (position_bijective x)
  map_rel_iff' := position_lt _ _

instance supportWellOrder (x : Surreal.{u}) : IsWellOrder _ (precedes x) :=
  ((supportIso x).trans (enumIsoToType (nu x)).toRelIsoLT).toRelEmbedding.isWellOrder

theorem support_type (x : Surreal.{u}) :
    type (precedes x) = lift.{u+1} (nu x) := by
  have h := ((supportIso x).trans (enumIsoToType (nu x)).toRelIsoLT).ordinal_lift_type_eq
  rwa [type_toType, lift_id'.{u,u+1}] at h

def support (x : Surreal.{u}) := Set.range fun e : active x => e.val.val
def terms (x : Surreal.{u}) := Set.range fun e : active x => Scale.term x e.val

theorem mem_support (e : Scale.{u}) : e.val ∈ support x ↔ coeff x e ≠ 0 := by
  rw [Scale.nonzero_iff]
  constructor
  · rintro ⟨⟨d,h⟩,t⟩
    exact Scale.ext_val (show d.val = e.val from t) ▸ h
  · exact fun h => ⟨⟨e,h⟩,rfl⟩

theorem empty_support : support x = ∅ ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨e,ne,_⟩ := Scale.first_nonzero hx
    have a := (mem_support e).mpr ne
    rw [h] at a
    exact a
  · rintro rfl
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro _ ⟨⟨e,h⟩,_⟩
    have c := (supportScan 0).inside e h
    exact (not_lt_of_ge (Ordinal.zero_le _)) (c.trans_eq ((nu_zero_iff _).mpr rfl))

/-- A formal sum with nonzero coefficients and decreasing exponents. -/
structure Series where
  size : Ordinal.{u}
  exponent : Set.Iio size → Surreal.{u}
  scalar : Set.Iio size → ℝ
  decreasing : StrictAnti exponent
  nonzero : ∀ i, scalar i ≠ 0

def Series.Represents (s : Series.{u}) (x : Surreal.{u}) :=
  ∀ (e : Scale.{u}) (r : ℝ), (coeff x e = r ∧ r ≠ 0) ↔
    ∃ i, s.exponent i = power e ∧ s.scalar i = r

def form (x : Surreal.{u}) : Series.{u} where
  size := nu x
  exponent i := power ((supportIso x).symm i).val
  scalar i := coeff x ((supportIso x).symm i).val
  decreasing := by
    intro i j h
    apply power_lt.mpr
    exact (supportIso x).symm.map_rel_iff.mpr h
  nonzero i := (Scale.nonzero_iff _).mpr ((supportIso x).symm i).property

theorem represents_form (x : Surreal.{u}) : (form x).Represents x := by
  intro e r
  constructor
  · rintro ⟨rfl,h⟩
    let a : active x := ⟨e,(Scale.nonzero_iff _).mp h⟩
    refine ⟨supportIso x a,?_⟩
    change power ((supportIso x).symm (supportIso x a)).val = power e ∧
      coeff x ((supportIso x).symm (supportIso x a)).val = coeff x e
    rw [RelIso.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · rintro ⟨i,h,rfl⟩
    have t : ((supportIso x).symm i).val = e := Scale.ext_val
      ((scale_value _).symm.trans ((congrArg omegaMap h).trans (scale_value _)))
    exact ⟨congrArg (coeff x) t.symm,(form x).nonzero i⟩

theorem support_eq {s : Series.{u}} (hs : s.Represents x) :
    support x = Set.range (fun i => omegaMap (s.exponent i)) := by
  ext m
  constructor
  · rintro ⟨⟨e,h⟩,rfl⟩
    obtain ⟨i,t,_⟩ := (hs e _).mp ⟨rfl,(Scale.nonzero_iff _).mpr h⟩
    exact ⟨i,(congrArg omegaMap t).trans (scale_value e)⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨e,t⟩ := onto (s.exponent i)
    change omegaMap (s.exponent i) ∈ support x
    rw [← t,scale_value,mem_support]
    obtain ⟨h,n⟩ := (hs e _).mpr ⟨i,t.symm,rfl⟩
    exact h.symm ▸ n

theorem unique_value {s : Series.{u}} (hx : s.Represents x) (hy : s.Represents y) : x = y := by
  apply Scale.coeff_injective
  funext e
  by_cases h : coeff x e = 0
  · by_contra ne
    exact ne ((hy e _).mp ⟨rfl,fun eq => ne (h.trans eq.symm)⟩ |>
      (hx e _).mpr |>.1)
  · exact ((hy e _).mpr ((hx e _).mp ⟨rfl,h⟩)).1.symm

variable {s t : Series.{u}}

theorem same_index (hs : s.Represents x) (ht : t.Represents x) (i : Set.Iio s.size) :
    ∃ j : Set.Iio t.size, t.exponent j = s.exponent i ∧ t.scalar j = s.scalar i := by
  obtain ⟨d,e⟩ := onto (s.exponent i)
  obtain ⟨j,h,a⟩ := (ht d _).mp ((hs d _).mpr ⟨i,e.symm,rfl⟩)
  exact ⟨j,h.trans e,a⟩

/-- Order rigidity of an ordinal enumeration, also for different proposed lengths. -/
theorem position_forced (hs : s.Represents x) (ht : t.Represents x) (i : Set.Iio s.size)
    (j : Set.Iio t.size) (e : t.exponent j = s.exponent i) : i.val = j.val := by
  revert j
  induction i using WellFoundedLT.induction
  rename_i i ih
  intro j e
  apply le_antisymm
  · by_contra! a
    let k : Set.Iio s.size := ⟨j.val,a.trans i.property⟩
    obtain ⟨l,h,_⟩ := same_index hs ht k
    have u : l = j := Subtype.ext (ih k a l h).symm
    exact (s.decreasing (show k < i from a)).ne (e.symm.trans (u ▸ h))
  · by_contra! a
    let l : Set.Iio t.size := ⟨i.val,a.trans j.property⟩
    obtain ⟨k,h,_⟩ := same_index ht hs l
    have u : k < i := s.decreasing.lt_iff_lt.mp (e ▸
      ((t.decreasing (show l < j from a)).trans_eq h.symm))
    exact u.ne (Subtype.ext (ih k u l h.symm))

theorem size_forced (hs : s.Represents x) (ht : t.Represents x) : s.size = t.size := by
  have le : ∀ {a b : Series.{u}}, a.Represents x → b.Represents x → a.size ≤ b.size := by
    intro a b ha hb
    by_contra! h
    let i : Set.Iio a.size := ⟨b.size,h⟩
    obtain ⟨j,e,_⟩ := same_index ha hb i
    exact (ne_of_lt j.property) (position_forced ha hb i j e).symm
  exact le_antisymm (le hs ht) (le ht hs)

theorem series_unique (hs : s.Represents x) (ht : t.Represents x) : s = t := by
  have h := size_forced hs ht
  cases s with
  | mk a f r u v =>
    cases t with
    | mk b g q w z =>
      change a = b at h
      subst b
      have e (i : Set.Iio a) : g i = f i ∧ q i = r i := by
        obtain ⟨j,p,c⟩ := same_index hs ht i
        have e : i = j := Subtype.ext (position_forced hs ht i j p)
        subst j
        exact ⟨p,c⟩
      cases funext (fun i => (e i).1)
      cases funext (fun i => (e i).2)
      rfl

theorem conway_normal_form (x : Surreal.{u}) : ∃! s : Series.{u}, s.Represents x :=
  ⟨form x,represents_form x,fun _ hs => series_unique hs (represents_form x)⟩

/-- The inner product in §2.3(ii) denotes the omega map of the inner sum. -/
structure Iterated where
  outer : Series.{u}
  inner : Set.Iio outer.size → Series.{u}

def Iterated.Represents (f : Iterated.{u}) (x : Surreal.{u}) :=
  f.outer.Represents x ∧ ∀ i, (f.inner i).Represents (f.outer.exponent i)

theorem iterated_normal_form (x : Surreal.{u}) : ∃! f : Iterated.{u}, f.Represents x := by
  refine ⟨⟨form x,fun i => form ((form x).exponent i)⟩,
    ⟨represents_form x,fun _ => represents_form _⟩,?_⟩
  rintro ⟨s,f⟩ ⟨hs,hf⟩
  have h : s = form x := series_unique hs (represents_form x)
  subst s
  change ∀ i, (f i).Represents ((form x).exponent i) at hf
  cases funext (fun i => series_unique (hf i) (represents_form _))
  rfl

end Dissertation.Phase2.NormalForm
