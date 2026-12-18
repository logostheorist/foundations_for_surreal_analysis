import SurrealAnalysis.Adjunction.P2CompoundBasic

/-! §3.1. Side closures, the two half cuts and the role of
coordinatewise choices. Earlier unary operations may be collected in
a small composition-closed family by passing to finite words. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Syntax
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open scoped Dissertation.Phase2.Cuesta

def down (S : Set Surreal.{u}) := {x | ∃ y ∈ S, x ≤ y}
def up (S : Set Surreal.{u}) := {x | ∃ y ∈ S, y ≤ x}

theorem side_closures {A B : Sides.{u}} (a : Dominates A B) (b : Dominates B A) :
    down A.L = down B.L ∧ up A.R = up B.R ∧ ∀ t, Between A t ↔ Between B t := by
  have l {A B : Sides.{u}} (h : Dominates A B) : down B.L ⊆ down A.L := by
    rintro x ⟨y,e,p⟩
    obtain ⟨z,u,v⟩ := h.1 _ e
    exact ⟨z,u,p.trans v⟩
  have r {A B : Sides.{u}} (h : Dominates A B) : up B.R ⊆ up A.R := by
    rintro x ⟨y,e,p⟩
    obtain ⟨z,u,v⟩ := h.2 _ e
    exact ⟨z,u,v.trans p⟩
  exact ⟨Set.Subset.antisymm (l b) (l a),Set.Subset.antisymm (r b) (r a),
    fun _ => ⟨transfer_between a,transfer_between b⟩⟩

theorem half_intervals :
    Presents halfCut.{u} (1/2) ∧ Presents quarterCut.{u} (1/2) ∧
    Between halfCut.{u} (1/4) ∧ ¬Between quarterCut.{u} (1/4) := by
  refine ⟨half_value,quarter_value,?_⟩
  norm_num [Between,halfCut,quarterCut]

theorem coordinate_iff {n : ℕ} {C D : Fin n → Sides.{u}}
    (h : ∀ i, Dominates (C i) (D i)) (k : ∀ i, Dominates (D i) (C i)) :
    ∀ x, PresentsTuple C x ↔ PresentsTuple D x :=
  fun _ => ⟨fun p i => (Arithmetic.mutually_cofinal (k i) (h i)).mp (p i),
    fun p i => (Arithmetic.mutually_cofinal (k i) (h i)).mpr (p i)⟩

theorem uncorrelated :
    ∃ S : Set (Inputs.{u} 2), (∀ i, ∃ x ∈ S, x i = 1) ∧
      ¬ ∃ x ∈ S, ∀ i, x i = 1 := by
  refine ⟨{![0,1],![1,0]},?_,?_⟩
  · intro i
    obtain ⟨i,h⟩ := i
    have q : i = 0 ∨ i = 1 := by omega
    rcases q with rfl|rfl
    · exact ⟨_,.inr rfl,rfl⟩
    · exact ⟨_,.inl rfl,rfl⟩
  · rintro ⟨_,rfl|rfl,h⟩
    · exact zero_ne_one (h 0)
    · exact zero_ne_one (h 1)

variable {I : Type u}

def wordEval (G : I → Surreal.{u} → Surreal.{u}) :
    List I → Surreal.{u} → Surreal.{u}
  | [] => id
  | i :: t => G i ∘ wordEval G t

theorem unary_enlargement (G : I → Surreal.{u} → Surreal.{u})
    (h : ∀ i, Generated (fun x : Inputs 1 => G i (x 0))) :
    (∀ i, wordEval G [i] = G i) ∧
    (∀ s t, wordEval G (s ++ t) = wordEval G s ∘ wordEval G t) ∧
    ∀ t, Generated (fun x : Inputs 1 => wordEval G t (x 0)) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro s t
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [List.cons_append,wordEval,ih,wordEval]
      rfl
  · intro t
    induction t with
    | nil => exact .coord 0
    | cons i t ih => exact (h i).compose ih

end Dissertation.Phase2.Compounds.Syntax
