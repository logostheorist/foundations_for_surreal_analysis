import SurrealAnalysis.Nested.P2NestedExp

/-! Negation and the unit scale in the numerical recursive relation.
The sign symmetry of the rank needs only the displayed recurrence. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Truncations
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.Phase2.NormalForm Dissertation.Phase2.Cuesta
open Dissertation.Nested Dissertation.GeneralRank
open Scale (coeff active)
open scoped Classical
variable {x y z : Surreal.{u}} {e d : Scale.{u}} {r : ℝ} {L : Scale.{u} → Surreal.{u}}

theorem neg_support (x : Surreal.{u}) : active (-x) = active x := by
  ext e
  rw [← e.nonzero_iff,← e.nonzero_iff]
  change e.coordinate (-x) ≠ 0 ↔ e.coordinate x ≠ 0
  rw [map_neg,neg_ne_zero]

theorem neg_trunc (p : Truncation x y) : Truncation (-x) (-y) := by
  apply agreement.mpr
  rw [neg_support]
  intro e h d l
  change d.coordinate (-x) = d.coordinate (-y)
  rw [map_neg,map_neg]
  exact congrArg Neg.neg (agreement.mp p e h d l)

theorem neg_sign (h : r ≠ 0) : sgn (-r) = -sgn r := by
  rcases lt_or_gt_of_ne h with l|l
  · simp [sgn,neg_pos.mpr l,not_lt.mpr l.le]
  · simp [sgn,l,not_lt.mpr (neg_nonpos.mpr l.le)]

theorem neg_witness (h : StandardWitness x y d e r) (ne : r ≠ 0) :
    StandardWitness (-x) (-y) d e (-r) := by
  obtain ⟨z,w,a,b,c,hx,hy⟩ := h
  refine ⟨-z,-w,?_,?_,?_,?_,?_⟩
  · unfold Higher
    rwa [neg_support]
  · unfold Higher
    rwa [neg_support]
  · unfold Lower
    rwa [neg_support]
  · rw [hx,neg_sign ne,map_neg,mul_neg,neg_add]
  · rw [hy,map_neg,mul_neg,neg_add,neg_add]

theorem level_neg {n : ℕ} (h : level L n x y) : level L n (-x) (-y) := by
  cases n with
  | zero => exact neg_trunc h
  | succ n =>
    obtain ⟨d,e,r,pa,pb,ne,b,k⟩ := h
    exact ⟨d,e,-r,pa,pb,neg_ne_zero.mpr ne,neg_witness b ne,k⟩

theorem related_neg (h : related L x y) : related L (-x) (-y) :=
  h.imp fun _ a => level_neg a

theorem strict_neg (h : Strict (related L) x y) : Strict (related L) (-x) (-y) :=
  ⟨neg_ne_zero.mpr h.1,neg_ne_zero.mpr h.2.1,related_neg h.2.2.1,
    fun eq => h.2.2.2 (neg_injective eq)⟩

theorem neg_rank {f : Surreal.{u} → Ordinal.{u}} (h : IsRank (Strict (related L)) f)
    (x : Surreal.{u}) : f x = f (-x) := by
  have k : IsRank (Strict (related L)) (fun t => f (-t)) := by
    intro t α
    change f (-t) ≤ α ↔ _
    rw [h]
    constructor
    · exact fun a z p => a _ (strict_neg p)
    · intro a z p
      have q := strict_neg p
      rw [neg_neg] at q
      simpa only [neg_neg] using a (-z) q
  exact congrFun (rank_unique h k) x

theorem vanishing_unit {f : Surreal.{u} → Ordinal.{u}} (h : IsRank (Strict (related L)) f)
    (inj : Function.Injective L) (l : L unitScale = 0) (r : ℝ) : f (real r) = 0 := by
  have e : related L = (rows L).Rel := by
    funext a b
    exact propext (exists_congr fun n => level_iff inj n)
  rw [e] at h
  exact real_rank inj l h _

theorem zero_higher (e : Scale.{u}) : Higher 0 e :=
  fun d h => False.elim ((d.nonzero_iff.mpr h) (coeff_zero d))
theorem zero_lower (e : Scale.{u}) : Lower 0 e :=
  fun d h => False.elim ((d.nonzero_iff.mpr h) (coeff_zero d))

/-- The application with zero common head and tail. -/
theorem normalized_step (h : PurelyInfinite (L d) ∧ L d ≠ 0)
    (k : PurelyInfinite (L e) ∧ L e ≠ 0) (ne : r ≠ 0)
    (a : related L (L d) (L e)) :
    related L (d.val * real (sgn r)) (e.val * real r) := by
  obtain ⟨n,g⟩ := a
  exact ⟨n+1,d,e,r,h,k,ne,⟨0,0,zero_higher _,zero_higher _,zero_lower _,
    (zero_add _).symm,by rw [zero_add,add_zero]⟩,g⟩

theorem related_refl (L : Scale.{u} → Surreal.{u}) (x : Surreal.{u}) :
    related L x x := ⟨0,refl x⟩

theorem normalized (h : PurelyInfinite (L e) ∧ L e ≠ 0) (ne : r ≠ 0) :
    related L (e.val * real (sgn r)) (e.val * real r) :=
  normalized_step h h ne (related_refl _ _)

theorem scale_relation (h : PurelyInfinite (L d) ∧ L d ≠ 0)
    (k : PurelyInfinite (L e) ∧ L e ≠ 0) (a : related L (L d) (L e)) :
    related L d.val e.val ∧ related L (-d.val) (-e.val) := by
  have t : related L d.val e.val := by
    simpa [sgn] using normalized_step h k (one_ne_zero : (1 : ℝ) ≠ 0) a
  exact ⟨t,related_neg t⟩

theorem exp_neg_rank {E : Surreal.{u} → Surreal.{u}} (p : ExpData E)
    {f : Surreal.{u} → Ordinal.{u}} (h : IsRank (Strict (expRelated E)) f)
    (x : Surreal.{u}) : f x = f (-x) := by
  have e : expRelated E = related p.logScale := by
    funext a b
    exact propext (exists_congr fun n => exp_level_iff p n)
  rw [e] at h
  exact neg_rank h x

end Dissertation.Phase2.Truncations
