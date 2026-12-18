import SurrealAnalysis.Inverses.InverseRanks
import SurrealAnalysis.Adjunction.GeneticSyntax

/-! A set of coefficients is supplied as the range of a small family.
Both shifts are finite genetic terms in the resulting indicators. -/
noncomputable section
universe u
namespace Dissertation.Inverse
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.SurdReview.Genetic
open scoped Classical

section Indicator
variable {I : Type u} (a : I → Surreal.{u})

def hit (x : Surreal.{u}) : Surreal.{u} := if x ∈ Set.range a then 1 else 0

def leftValue (x : Surreal.{u}) (i : I) := 0 - (x-a i)*(x-a i)

def bounds (x : Surreal.{u}) : Sides.{u} := ⟨Set.range (leftValue a x),∅⟩

theorem indicator_cut (x : Surreal.{u}) : Presents (bounds a x) (hit a x) := by
  unfold hit
  split
  next h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
    · rintro _ ⟨j,rfl⟩
      exact (_root_.sub_le_self _ (mul_self_nonneg _)).trans_lt zero_lt_one
    · intro y hy
      have p := hy.1 _ (show leftValue a (a i) i ∈ (bounds a (a i)).L from ⟨i,rfl⟩)
      simp only [leftValue,_root_.sub_self,zero_mul] at p
      rw [← emb_unit,length_ordinal,← Ordinal.succ_zero]
      apply Order.succ_le_iff.mpr
      apply toSurreal.lt_iff_lt.mp
      rw [Dissertation.B049.emb_zero]
      exact p.trans_le (le_length y)
  next h =>
    refine ⟨⟨?_,fun _ k => False.elim k⟩,?_⟩
    · rintro _ ⟨j,rfl⟩
      have ne : x - a j ≠ 0 := sub_ne_zero.mpr fun e => h ⟨j,e.symm⟩
      exact sub_neg.mpr (mul_self_pos.mpr ne)
    · intro y _
      rw [length_zero]
      exact Ordinal.zero_le _

/-- Run these same terms on arbitrary input sides. Unused slots have
one assignment, including when either or both sides are empty. -/
def onSides (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨Set.range (fun j : I × Assign (fun _ : Fin 1 => A) (fun _ => False) (fun _ => False) =>
    leftValue a x j.1), ∅⟩

theorem indicator_uniform (x : Surreal.{u}) (A : Sides.{u}) :
    Presents (onSides a x A) (hit a x) := by
  have eq : onSides a x A = bounds a x := by
    unfold onSides bounds
    congr 1
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.1,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i,(assign_empty _).exists.choose⟩,rfl⟩
  rw [eq]
  exact indicator_cut a x

private def coeff (k : Option I) : Op.{u} 0 := fun _ => k.elim 0 a
private def unusedMask : Mask 1 := ⟨fun _ => False,fun _ => False⟩

theorem indicator_admitted : Admitted (fun x : Inputs.{u} 1 => hit a (x 0)) := by
  let f := fun x : Inputs.{u} 1 => hit a (x 0)
  have c (i : Option I) : Expr (ar := fun _ => 0) (coeff a) f unusedMask
      (fun _ _ => i.elim 0 a) :=
    .app i (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  let l : Family (ar := fun _ => 0) (coeff a) f :=
    ⟨I,fun _ => unusedMask,fun i x _ => leftValue a (x 0) i,fun i =>
      .sub (c none) (.mul (.sub (.coord 0) (c (some i))) (.sub (.coord 0) (c (some i))))⟩
  let r : Family (ar := fun _ => 0) (coeff a) f :=
    ⟨PEmpty,(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i)⟩
  have ev (x : Inputs.{u} 1) : Presents (cuts l r x) (f x) := by
    have e : cuts l r x = bounds a (x 0) := by
      unfold cuts bounds
      congr 1
      · ext y
        constructor
        · rintro ⟨j,rfl⟩
          exact ⟨j.1,rfl⟩
        · rintro ⟨i,rfl⟩
          exact ⟨⟨i,(fun j => False.elim j.property),(fun j => False.elim j.property)⟩,rfl⟩
      · ext y
        exact ⟨fun ⟨j,_⟩ => PEmpty.elim j.1,fun h => False.elim h⟩
    rw [e]
    exact indicator_cut a _
  exact ⟨Presentation.adj (ar := fun _ => 0) (G := coeff a) (fun i => .literal (i.elim 0 a))
    ⟨l,r,fun x => (ev x).1,fun x => inverse_domination (ev x)⟩⟩

end Indicator

def low (n : ℕ) : Surreal.{u} := toSurreal n
def high (n : ℕ) : Surreal.{u} := toSurreal (eps 0 + n)
def E : Surreal.{u} := high 0

def mark (a : ℕ → Surreal.{u}) := hit (fun n : ULift.{u} ℕ => a n.down)
def next (a : ℕ → Surreal.{u}) (n : ℕ) := a (n+1)
def point (b : Surreal.{u}) := mark (fun _ => b)

def forward (x : Surreal.{u}) :=
  x + mark low x - E * point E x - mark (next high) x

def backward (x : Surreal.{u}) :=
  x - mark (next low) x + E * point 0 x + mark high x

theorem both_admitted :
    Admitted (fun x : Inputs.{u} 1 => forward (x 0)) ∧
    Admitted (fun x : Inputs.{u} 1 => backward (x 0)) := by
  have m (a : ℕ → Surreal.{u}) : Presentation (fun x : Inputs.{u} 1 => mark a (x 0)) :=
    Classical.choice (indicator_admitted (fun i : ULift.{u} ℕ => a i.down))
  exact ⟨⟨.sub (.sub (.add (.coord 0) (m low)) (.mul (.literal E) (m (fun _ => E))))
      (m (next high))⟩,
    ⟨.add (.add (.sub (.coord 0) (m (next low))) (.mul (.literal E) (m (fun _ => 0))))
      (m high)⟩⟩

end Dissertation.Inverse
