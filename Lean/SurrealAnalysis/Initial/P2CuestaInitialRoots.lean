import SurrealAnalysis.Initial.P2CuestaSignTransfer
import SurrealAnalysis.Hulls.P2WitnessIteration

/-! A root-closed surreal subfield has root-closed initial core.
Consequently the least real-closed subfield containing initial generators
is initial, whenever a real-closed overfield is supplied. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Ehrlich
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs Dissertation.Phase2.Arithmetic
variable {x y z : Surreal.{u}}
universe v
open Polynomial
variable {F : Subfield Surreal.{u}} {K : Type v} [LinearOrderedField K] {i : F →+* K} {a : K}

open Dissertation.Phase2.Witness.Hull (RealClosed RootClosed Over inherited over_iff)
variable {B : Subfield Surreal.{u}}

theorem agree_zero (p : F[X]) (e : AgreeThrough i x a p.natDegree) :
    p.eval₂ F.subtype x = 0 ↔ p.eval₂ i a = 0 := by
  have g := e p le_rfl
  have l := e (-p) (natDegree_neg _).le
  rw [eval₂_neg,eval₂_neg,neg_pos,neg_pos] at l
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,g,l]

theorem root_mem (r : RootClosed B) (h : F ≤ B) {p : F[X]} (nz : p ≠ 0)
    (z : p.eval₂ F.subtype x = 0) : x ∈ B := by
  apply r (p.map F.subtype) (map_ne_zero nz) _ x
  · rwa [eval_map]
  · intro i _
    rw [coeff_map]
    exact h (p.coeff i).property

theorem independent (r : RootClosed B) (h : F ≤ B) (nx : x ∉ B) (k : ℕ) :
    x^(k+1) ∉ values F x k := by
  rintro ⟨p,hp,e⟩
  have nz : (X : F[X])^(k+1) - p ≠ 0 := by
    intro d
    have t := congrArg natDegree (sub_eq_zero.1 d)
    rw [natDegree_X_pow] at t
    omega
  exact nx (root_mem r h nz (by rw [eval₂_sub,eval₂_X_pow,e,sub_self]))

theorem first_missing (ny : y ∉ F) :
    ∃ x, Extends x y ∧ x ∉ F ∧ First F x := by
  let E := {z | Extends z y ∧ z ∉ F}
  have m : y ∈ E := ⟨extends_refl y,ny⟩
  obtain ⟨x,⟨h,nx⟩,e⟩ := csInf_mem (Set.Nonempty.image length (show E.Nonempty from ⟨_,m⟩))
  refine ⟨x,h,nx,?_⟩
  intro z l
  by_contra nz
  exact (prior_shorter l).not_le (e.trans_le (csInf_le' ⟨z,⟨extends_trans l.1 h,nz⟩,rfl⟩))

theorem prefix_matches (f : Initial F) (p : Extends x y) (nx : x ∉ F) :
    MatchesCut F.subtype x y := by
  intro b
  have k : ¬ Extends x b.val := fun e => nx (f _ b.property _ e)
  constructor
  · change b.val < x ↔ b.val < y
    exact ⟨fun l => lt_of_not_ge fun t => k (interval_prefix t l.le p (extends_refl _)),
      fun l => lt_of_not_ge fun t => k (interval_prefix t l.le (extends_refl _) p)⟩
  · change x < b.val ↔ y < b.val
    exact ⟨fun l => lt_of_not_ge fun t => k (interval_prefix l.le t (extends_refl _) p),
      fun l => lt_of_not_ge fun t => k (interval_prefix l.le t p (extends_refl _))⟩

theorem core_roots (r : RootClosed B) : RootClosed (core B) := by
  intro p nz c y hy
  obtain ⟨q,rfl⟩ := (mem_lifts _).1 (over_iff.1 c)
  have nq : q ≠ 0 := by rintro rfl; exact nz (Polynomial.map_zero _)
  rw [eval_map] at hy
  by_contra ny
  obtain ⟨x,h,nx,s⟩ := first_missing ny
  have nb : x ∉ B := by
    intro m
    apply nx
    intro z e
    by_cases k : z = x
    · exact k.symm ▸ m
    exact core_le B (s z ⟨e,k⟩)
  have w := prefix_matches (core_initial B) h nx
  have e := agree_through (core_initial B) s w (fun _ _ k => k) q.natDegree
    (fun k _ => independent r (core_le B) nb k)
  exact nb (root_mem r (core_le B) nq ((agree_zero q e).2 hy))

theorem core_real_closed (r : RealClosed B) : RealClosed (core B) :=
  (inherited (core_le B) r).1 (core_roots ((inherited le_rfl r).2 r))

def rootHull (S : Set Surreal.{u}) :=
  sInf {E : Subfield Surreal.{u} | S ⊆ E ∧ RootClosed E}

theorem rootHull_contains (S : Set Surreal.{u}) : S ⊆ rootHull S :=
  fun _ m => Subfield.mem_sInf.2 (fun _ k => k.1 m)

theorem rootHull_le {S : Set Surreal.{u}} (h : S ⊆ B) (r : RootClosed B) :
    rootHull S ≤ B := sInf_le (show B ∈ {E : Subfield Surreal | S ⊆ E ∧ RootClosed E} from ⟨h,r⟩)

theorem rootHull_closed (S : Set Surreal.{u}) : RootClosed (rootHull S) := by
  intro p nz h x e
  exact Subfield.mem_sInf.2 fun B k => k.2 p nz
    (fun i m => rootHull_le k.1 k.2 (h i m)) x e

theorem rootHull_initial {S : Set Surreal.{u}} (init : Initial S) : Initial (rootHull S) := by
  have c : rootHull S ≤ core (rootHull S) :=
    rootHull_le (fun x m => (init x m).mono (rootHull_contains S)) (core_roots (rootHull_closed S))
  exact fun _ h => c h

theorem rootHull_real {S : Set Surreal.{u}} (h : S ⊆ B) (r : RealClosed B) :
    RealClosed (rootHull S) :=
  (inherited (rootHull_le h ((inherited le_rfl r).2 r)) r).1 (rootHull_closed _)

/-- Ehr2001d for the generated real-closed subfield, without an ambient
real closedness premise. The assumption identifies the generated field. -/
theorem ehrlich_d {S : Set Surreal.{u}} (init : Initial S) {C : Sides.{u}} (p : Presents C x)
    (l : C.L ⊆ S) (t : C.R ⊆ S) (r : RealClosed B) (h : insert x S ⊆ B)
    (least : ∀ D : Subfield Surreal.{u}, RealClosed D → insert x S ⊆ D → B ≤ D) :
    Initial B := by
  have k := least _ (core_real_closed r) (fun y m => (initial_insert init p l t y m).mono h)
  exact fun _ m => k m

theorem ehrlich_d_exists {S : Set Surreal.{u}} (init : Initial S) {C : Sides.{u}}
    (p : Presents C x) (l : C.L ⊆ S) (t : C.R ⊆ S) (r : RealClosed B) (h : insert x S ⊆ B) :
    Initial (rootHull (insert x S)) ∧ RealClosed (rootHull (insert x S)) ∧
    (insert x S ⊆ rootHull (insert x S)) ∧
    ∀ D : Subfield Surreal.{u}, RealClosed D → insert x S ⊆ D → rootHull (insert x S) ≤ D :=
  ⟨rootHull_initial (initial_insert init p l t),rootHull_real h r,rootHull_contains _,
    fun _ u k => rootHull_le k ((inherited le_rfl u).2 u)⟩

end Dissertation.Phase2.Cuesta.Ehrlich
