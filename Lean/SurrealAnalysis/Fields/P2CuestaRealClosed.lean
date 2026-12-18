import SurrealAnalysis.Initial.P2CuestaSmallFields

/-! The ordered algebraic maximality criterion for real closedness,
including ordered field extensions in a higher universe. -/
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

open Dissertation.Phase2.Witness.Hull (RootClosed Over over_iff)

def fieldCut (i : F →+* K) (a : K) : Sides.{u} :=
  ⟨Subtype.val '' {b : F | i b < a},Subtype.val '' {b : F | a < i b}⟩

theorem fieldCut_exists [Small.{u} F] (mono : StrictMono i) (a : K) :
    ∃! x, Presents (fieldCut i a) x := by
  have : Small.{u} (fieldCut i a).L := by unfold fieldCut;dsimp;infer_instance
  have : Small.{u} (fieldCut i a).R := by unfold fieldCut;dsimp;infer_instance
  apply small_value
  rintro _ ⟨b,h,rfl⟩ _ ⟨c,k,rfl⟩
  exact mono.lt_iff_lt.1 ((show i b < a from h).trans k)

theorem cut_matches (h : a ∉ Set.range i) (k : Presents (fieldCut i a) x) : MatchesCut i x a := by
  have l (b : F) (m : i b < a) : b.val < x := k.1.1 _ ⟨b,m,rfl⟩
  have r (b : F) (m : a < i b) : x < b.val := k.1.2 _ ⟨b,m,rfl⟩
  intro b
  have ne : i b ≠ a := fun e => h ⟨b,e⟩
  exact ⟨⟨fun t => (lt_or_gt_of_ne ne).resolve_right (fun m => (r b m).asymm t),l b⟩,
    ⟨fun t => (lt_or_gt_of_ne ne).resolve_left (fun m => (l b m).asymm t),r b⟩⟩

theorem outside (h : a ∉ Set.range i) (k : Presents (fieldCut i a) x) : x ∉ F := by
  intro m
  let b := (⟨x,m⟩ : F)
  have e := cut_matches h k b
  exact h ⟨b,le_antisymm (le_of_not_gt (mt e.2.2 (lt_irrefl x))) (le_of_not_gt (mt e.1.2 (lt_irrefl x)))⟩

theorem fieldCut_initial (f : Initial F) (k : Presents (fieldCut i a) x) : First F x := by
  have l : (fieldCut i a).L ⊆ (F : Set Surreal) := fun _ ⟨b,_,e⟩ => e ▸ b.property
  have r : (fieldCut i a).R ⊆ (F : Set Surreal) := fun _ ⟨b,_,e⟩ => e ▸ b.property
  intro t p
  have w := initial_insert f k l r x (Set.mem_insert _ _) t p.1
  exact (Set.mem_insert_iff.1 w).resolve_left p.2

theorem agrees (f : Initial F) (r : RootClosed F) (mono : StrictMono i)
    (h : a ∉ Set.range i) (k : Presents (fieldCut i a) x) (n : ℕ) :
    AgreeThrough i x a n :=
  agree_through f (fieldCut_initial f k) (cut_matches h k) mono n
    (fun j _ => independent r le_rfl (outside h k) j)

/-- A small initial subfield algebraically closed in Surreal is closed
under roots in every ordered extension. -/
theorem small_maximal [Small.{u} F] (f : Initial F) (r : RootClosed F)
    (mono : StrictMono i) (p : F[X]) (nz : p ≠ 0) (e : p.eval₂ i a = 0) : a ∈ Set.range i := by
  by_contra h
  obtain ⟨x,k,_⟩ := fieldCut_exists mono a
  have z := (agree_zero p (agrees f r mono h k _)).2 e
  exact outside h k (root_mem r le_rfl nz z)

/-- No ordered extension of the surreal field contains a new element
algebraic over the surreals. Only the coefficients of one polynomial
are needed in the small initial subfield. -/
theorem real_closed (j : Surreal.{u} →+* K) (mono : StrictMono j)
    (p : Polynomial Surreal.{u}) (nz : p ≠ 0) (e : p.eval₂ j a = 0) : a ∈ Set.range j := by
  obtain ⟨F,sm,s,f,r⟩ := small_field (Set.range p.coeff)
  have c : Over (F : Set Surreal) p := fun n _ => s ⟨n,rfl⟩
  obtain ⟨q,t⟩ := (mem_lifts _).1 (over_iff.1 c)
  change q.map F.subtype = p at t
  subst p
  have nq : q ≠ 0 := by rintro rfl; exact nz (Polynomial.map_zero _)
  rw [eval₂_map] at e
  have l : StrictMono (j.comp F.subtype) := fun _ _ k => mono k
  obtain ⟨b,hb⟩ := small_maximal f r l q nq e
  exact ⟨b.val,hb⟩

theorem algebraic_onto [Algebra Surreal.{u} K] [Algebra.IsAlgebraic Surreal.{u} K]
    (mono : StrictMono (algebraMap Surreal.{u} K)) :
    Function.Surjective (algebraMap Surreal.{u} K) := by
  intro t
  obtain ⟨p,nz,e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Surreal.{u}) t
  rw [aeval_def] at e
  exact real_closed _ mono p nz e

end Dissertation.Phase2.Cuesta.Ehrlich
