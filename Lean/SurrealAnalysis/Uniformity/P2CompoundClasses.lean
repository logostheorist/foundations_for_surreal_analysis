import SurrealAnalysis.Uniformity.P2CompoundInputs

/-! Equality of values, equality of intervals, and equality of the
two option sets. Sizes use Small at the game universe. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.B025
open scoped Dissertation.Phase2.Cuesta

def realizations (A : Sides.{u}) := {x | Between A x}
def presentations (x : Surreal.{u}) := {A : Sides.{u} |
  Small.{u} A.L ∧ Small.{u} A.R ∧ Presents A x}

theorem many_realizations {A : Sides.{u}} (s : Separated A)
    [Small.{u} A.L] [Small.{u} A.R] : ¬Small.{u} (realizations A) := by
  intro h
  let B : Sides.{u} := ⟨A.L ∪ realizations A,A.R⟩
  have sep : Separated B := by
    rintro x (p|p) y q
    · exact s x p y q
    exact p.2 _ q
  obtain ⟨x,hx,_⟩ := small_value sep
  have p : x ∈ realizations A := ⟨fun _ a => hx.1.1 _ (.inl a),hx.1.2⟩
  exact lt_irrefl _ (hx.1.1 x (.inr p))

theorem many_presentations (x : Surreal.{u}) : ¬Small.{u} (presentations x) := by
  intro h
  let V := ⋃ p : presentations x, p.val.L
  haveI : ∀ p : presentations x, Small.{u} p.val.L := fun p => p.property.1
  haveI : Small.{u} V := small_iUnion _
  let B : Sides.{u} := ⟨∅,insert x V⟩
  have sep : Separated B := fun _ p => False.elim p
  obtain ⟨t,ht,_⟩ := small_value sep
  have l : t < x := ht.1.2 _ (.inl rfl)
  let C : Sides.{u} := ⟨insert t (canonical x).L,(canonical x).R⟩
  have p := canonical_presents x
  haveI : Small.{u} (canonical x).L := stage_small _ (Dissertation.B060.length x)
    (fun _ q => prior_shorter q.1)
  haveI : Small.{u} (canonical x).R := stage_small _ (Dissertation.B060.length x)
    (fun _ q => prior_shorter q.1)
  have k : C ∈ presentations x := by
    refine ⟨?_,?_,cofinal_value p ⟨fun a q => ⟨a,.inr q,le_rfl⟩,
      fun a q => ⟨a,q,le_rfl⟩⟩ ⟨?_,p.1.2⟩⟩
    · change Small.{u} (insert t (canonical x).L : Set Surreal)
      infer_instance
    · change Small.{u} (canonical x).R
      infer_instance
    rintro _ (rfl|q)
    · exact l
    exact p.1.1 _ q
  exact lt_irrefl _ (ht.1.2 t (.inr (Set.mem_iUnion.mpr ⟨⟨C,k⟩,.inl rfl⟩)))

theorem domination_of_subset {A B : Sides.{u}} {x : Surreal.{u}} (p : Between A x)
    (q : Between B x) (h : realizations A ⊆ realizations B) : Dominates A B := by
  constructor
  · intro t k
    by_contra! e
    have r : t ∈ realizations A := ⟨e,fun _ z => (q.1 _ k).trans (p.2 _ z)⟩
    exact lt_irrefl _ ((h r).1 t k)
  intro t k
  by_contra! e
  have r : t ∈ realizations A := ⟨fun _ z => (p.1 _ z).trans (q.2 _ k),e⟩
  exact lt_irrefl _ ((h r).2 t k)

theorem same_realizations {A B : Sides.{u}} (p : (realizations A).Nonempty) :
    realizations A = realizations B ↔ down A.L = down B.L ∧ up A.R = up B.R := by
  obtain ⟨x,hx⟩ := p
  constructor
  · intro e
    have hy : x ∈ realizations B := e ▸ hx
    have t := side_closures (domination_of_subset hx hy e.subset)
      (domination_of_subset hy hx e.symm.subset)
    exact ⟨t.1,t.2.1⟩
  rintro ⟨l,r⟩
  have dom {C D : Sides.{u}} (a : down C.L = down D.L) (b : up C.R = up D.R) :
      Dominates C D := by
    constructor
    · intro t h
      change t ∈ down C.L
      rw [a]
      exact ⟨t,h,le_rfl⟩
    intro t h
    change t ∈ up C.R
    rw [b]
    exact ⟨t,h,le_rfl⟩
  exact Set.ext (side_closures (dom l r) (dom l.symm r.symm)).2.2

theorem same_simplest {A B : Sides.{u}} {x y : Surreal.{u}}
    (p : Presents A x) (q : Presents B y) (e : realizations A = realizations B) : x = y := by
  have r : Between B x := (Set.ext_iff.mp e x).mp p.1
  have t : Between A y := (Set.ext_iff.mp e y).mpr q.1
  exact unique_value (A := B) ⟨r,fun z l => (p.2 y t).trans (q.2 z l)⟩ q

theorem small_projection {n : ℕ} (S : Set (Inputs.{u} n)) [Small.{u} S] (i : Fin n) :
    Small.{u} ((fun x : Inputs.{u} n => x i) '' S) := small_image _ _

theorem small_slots {n : ℕ} {C : Fin n → Sides.{u}} {x : Inputs n}
    (p : Eval.SetInput C x) (i : Fin n) :
    Small.{u} (projectSlots C i).L ∧ Small.{u} (projectSlots C i).R ∧
      Presents (projectSlots C i) (x i) := by
  rw [project_slots_eq]
  exact ⟨p.2.1 i,p.2.2 i,p.1 i⟩

theorem different_options :
    ∃ A B : Sides.{u}, A ≠ B ∧ realizations A = realizations B ∧
      Presents A (1/2) ∧ Presents B (1/2) := by
  let B : Sides.{u} := ⟨{-1,0},{1}⟩
  have p : Dominates halfCut B := by
    constructor
    · rintro _ (rfl|rfl)
      · exact ⟨_,rfl,(neg_lt_zero.mpr zero_lt_one).le⟩
      exact ⟨_,rfl,le_rfl⟩
    exact fun _ h => ⟨_,h,le_rfl⟩
  have q : Dominates B halfCut :=
    ⟨fun _ h => ⟨_,.inr h,le_rfl⟩,fun _ h => ⟨_,h,le_rfl⟩⟩
  refine ⟨halfCut,B,?_,Set.ext (side_closures p q).2.2,half_value,
    (Arithmetic.mutually_cofinal q p).mp half_value⟩
  intro e
  have h : (-1 : Surreal.{u}) ∈ halfCut.L := e.symm ▸ (show (-1 : Surreal.{u}) ∈ B.L from .inl rfl)
  exact (neg_ne_zero.mpr one_ne_zero) h

end Dissertation.Phase2.Compounds.Syntax
