import SurrealAnalysis.Initial.P2CuestaTreeFull
import SurrealAnalysis.Embeddings.P2CuestaNumbers
import SurrealAnalysis.Initial.P2B107Coverage

/-! Corrected tree intersection theorem, with the two character requirements
and small nonempty bounds. No representation or fullness axiom is assumed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Cuesta.Tree
open Dissertation.B025 Dissertation.SurdReview Dissertation.B045.Address
open Dissertation.B060 (length)
open Dissertation.Phase2.Signs
variable {X : Type (u+1)} (T : Signs.Tree X) {x y z : X}

open B107

def canonicalTree : ClusterH.Tree.{u} Surreal.{u} where
  day := length
  L x := (canonical x).L
  R x := (canonical x).R
  inc := Extends
  small x := by
    obtain ⟨_,_⟩ := Lurie.canonical_sets x
    infer_instance
  earlier x _ h := h.elim (fun l => prior_shorter l.1) (fun r => prior_shorter r.1)
  between x := (canonical_presents x).1
  cone _ _ h := canonical_interval.1 h

variable [LinearOrder X] (lex : T.Lexicographic)
include lex

theorem onto_of_complete (c : B107.Complete.{u} X) : Function.Surjective (code T) := by
  let S := Set.range (code T)
  have init : ∀ p q : Surreal.{u}, Extends p q → q ∈ S → p ∈ S := by
    rintro p _ pre ⟨x,rfl⟩
    by_cases e : p = code T x
    · exact ⟨x,e.symm⟩
    obtain ⟨z,_,d⟩ := initial T lex (y := x) ⟨pre,e⟩
    exact ⟨z,d⟩
  have smaller {A : Set Surreal.{u}} (h : Small.{u} A) : Small.{u} (code T ⁻¹' A) :=
    small_of_injective (f := fun p : code T ⁻¹' A => (⟨code T p.val,p.property⟩ : A))
      (fun _ _ e => Subtype.ext ((strict T lex).injective (congrArg Subtype.val e)))
  suffices h : S = Set.univ from fun z => show z ∈ S by rw [h]; exact Set.mem_univ z
  apply ClusterH.full_image canonicalTree S init
  intro L R sm sub sep
  have sl := smaller (A := L) (small_of_injective (Set.inclusion_injective (Set.subset_union_left (t := R))))
  have sr := smaller (A := R) (small_of_injective (Set.inclusion_injective (Set.subset_union_right (s := L))))
  obtain ⟨x,l,r⟩ := c _ _ sl sr (fun a ha b hb =>
    (strict T lex).lt_iff_lt.1 (sep _ ha _ hb))
  refine ⟨_,⟨x,rfl⟩,?_,?_⟩
  · intro a ha
    obtain ⟨p,rfl⟩ := sub (Or.inl ha)
    exact strict T lex (l p ha)
  · intro a ha
    obtain ⟨p,rfl⟩ := sub (Or.inr ha)
    exact strict T lex (r p ha)

theorem complete_of_onto (onto : Function.Surjective (code T)) : B107.Complete.{u} X := by
  intro L R sl sr sep
  have sep' : Separated (⟨code T '' L,code T '' R⟩ : Sides.{u}) := by
    rintro _ ⟨a,i,rfl⟩ _ ⟨b,j,rfl⟩
    exact strict T lex (sep _ i _ j)
  obtain ⟨z,m,_⟩ := small_value sep'
  obtain ⟨x,rfl⟩ := onto z
  exact ⟨x,fun a h => (strict T lex).lt_iff_lt.1 (m.1.1 _ ⟨a,h,rfl⟩),
    fun b h => (strict T lex).lt_iff_lt.1 (m.1.2 _ ⟨b,h,rfl⟩)⟩

theorem complete_iff_onto : B107.Complete.{u} X ↔ Function.Surjective (code T) :=
  ⟨onto_of_complete T lex,complete_of_onto T lex⟩

theorem tree_intersection :
    (T.Full ↔ T.Complete) ∧
    (T.Complete ↔
      (∀ a b : X, a < b → ∃ x, a < x ∧ x < b) ∧
      (∀ L : Set X, Small.{u} L → ∃ x, ∀ a ∈ L, a < x) ∧
      (∀ R : Set X, Small.{u} R → ∃ x, ∀ b ∈ R, x < b) ∧ B107.Nested.{u} X) := by
  have e : T.Complete ↔ B107.Complete.{u} X := ⟨fun h => h.2,fun h => ⟨lex,h⟩⟩
  exact ⟨(full_iff_onto T lex).trans (((complete_iff_onto T lex).symm).trans e.symm),
    e.trans B107.characterization⟩

theorem simplest_convex (S : Set X) (h : S.Nonempty) (k : Set.OrdConnected S) :
    ∃! x, x ∈ S ∧ ∀ y ∈ S, x = y ∨ T.before x y := by
  obtain ⟨x,hx,e⟩ := csInf_mem (h.image T.rank)
  have least (z) (hz : z ∈ S) : ¬ T.before z x :=
    fun p => (rank_lt T p).not_le (e.trans_le (csInf_le' ⟨z,hz,rfl⟩))
  have simple (y) (hy : y ∈ S) : x = y ∨ T.before x y := by
    by_contra! a
    obtain ⟨z,p,_,⟨l,r⟩|⟨l,r⟩⟩ := (lex x y).1 ⟨a.1,a.2,least y hy⟩
    · exact least z (k.out' hx hy ⟨l.le,r.le⟩) p
    · exact least z (k.out' hy hx ⟨l.le,r.le⟩) p
  exact ⟨x,⟨hx,simple⟩,fun y ⟨hy,m⟩ => (m x hx).resolve_right (least y hy)⟩

theorem simplest_intersection (c : T.Complete)
    (o : Ordinal.{u}) (L R : Set.Iio o → Set X)
    (h : ∀ i, Small.{u} (L i) ∧ Small.{u} (R i) ∧ (L i).Nonempty ∧
      (R i).Nonempty ∧ (B107.gap (L i) (R i)).Nonempty)
    (d : ∀ i j, i ≤ j → B107.gap (L j) (R j) ⊆ B107.gap (L i) (R i)) :
    ∃! x, (∀ i, x ∈ B107.gap (L i) (R i)) ∧
      ∀ y, (∀ i, y ∈ B107.gap (L i) (R i)) → x = y ∨ T.before x y := by
  obtain ⟨x,k⟩ := B107.nested_of_complete (A := X) c.2 o L R h d
  apply simplest_convex T lex {y | ∀ i, y ∈ B107.gap (L i) (R i)} ⟨x,k⟩
  constructor
  rintro a l b r y ⟨ay,yb⟩ i
  exact ⟨fun z m => ((l i).1 z m).trans_le ay,fun z m => yb.trans_lt ((r i).2 z m)⟩

end Dissertation.Phase2.Cuesta.Tree
