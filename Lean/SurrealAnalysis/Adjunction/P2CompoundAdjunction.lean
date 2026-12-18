import SurrealAnalysis.Compounds.P2CompoundGrid

/-! A slot-free typed genetic presentation of the extension from the grid.
All occurrences of the unary step are evaluated at affine translates of
individual coordinates, including reversed translates. -/
noncomputable section
namespace Dissertation.Phase2.Compounds.Grid
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 Dissertation.Selectors
universe u
variable {k : ℕ}

abbrev Primitive := Option (ULift.{u} ℕ)

def arity : Primitive.{u} → ℕ
  | none => 1
  | some _ => 0

def ground : (i : Primitive.{u}) → Op.{u} (arity i)
  | none => fun x => step (x (0 : Fin 1))
  | some n => fun _ => n.down

theorem ground_admitted (i : Primitive.{u}) : Admitted (ground i) := by
  cases i with
  | none => exact step_admitted
  | some n => exact ⟨.literal (n.down : Surreal.{u})⟩

def emptyMask (k : ℕ) : Mask k := ⟨fun _ => False,fun _ => False⟩

abbrev Valid (f : Op.{u} k) (v : Op.{u} k) :=
  Expr (ar := arity) ground f (emptyMask k) (fun x _ => v x)

theorem const_valid (f : Op.{u} k) (n : ℕ) : Valid f (fun _ => n) :=
  .app (some (ULift.up n)) (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i)

theorem step_valid {f v : Op.{u} k} (h : Valid f v) : Valid f (fun x => step (v x)) :=
  .app none (fun _ x _ => v x) (fun _ => h)

theorem weight_valid (f : Op.{u} k) (n : Lattice k) (t : List (Fin k)) :
    Valid f (fun x => weight n x t) := by
  have one : Valid f (fun _ => 1) := by simpa only [Nat.cast_one] using const_valid f 1
  induction t with
  | nil => exact one
  | cons i t ih =>
    have c : Valid f (fun x => x i) := .coord i
    have a : Valid f (fun x => x i - n i) := .sub c (const_valid f (n i))
    have b : Valid f (fun x => n i - x i) := .sub (const_valid f (n i)) c
    exact .mul (.mul (step_valid a) (step_valid b)) ih

theorem option_valid (p : Lattice k → ℕ) (i : Index p) :
    Valid (extension.{u} p) (option p i) := by
  have one : Valid (extension.{u} p) (fun _ => 1) := by
    simpa only [Nat.cast_one] using const_valid (extension.{u} p) 1
  exact .sub (.mul (.add (const_valid _ i.2.val) one)
    (weight_valid _ i.1 (List.finRange k))) one

def left (p : Lattice k → ℕ) : Family (ar := arity) ground (extension.{u} p) :=
  ⟨ULift.{u} (Index p), fun _ => emptyMask k,
    fun i x _ => option p i.down x, fun i => option_valid p i.down⟩

def right (p : Lattice k → ℕ) : Family (ar := arity) ground (extension.{u} p) :=
  ⟨PEmpty,(fun i => nomatch i),(fun i => nomatch i),(fun i => nomatch i)⟩

theorem cuts_eq (p : Lattice k → ℕ) (x : Inputs.{u} k) :
    cuts (left p) (right p) x = sides p x := by
  unfold cuts sides
  congr 1
  · ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.1.down,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨⟨i⟩,fun j => False.elim j.property,fun j => False.elim j.property⟩,rfl⟩
  · ext y
    exact ⟨fun ⟨i,_⟩ => PEmpty.elim i.1,fun h => False.elim h⟩

/-- Re-evaluate the exact same option terms at arbitrary input presentations,
with only the slots they use. This is stronger than the canonical syntax check. -/
def onPresentation (p : Lattice k → ℕ) (x : Inputs.{u} k) (C : Fin k → Sides.{u}) : Sides.{u} :=
  ⟨Set.range (fun i : Index p × Assign C (emptyMask k).left (emptyMask k).right =>
    option p i.1 x),∅⟩

theorem onPresentation_eq (p : Lattice k → ℕ) (x : Inputs.{u} k) (C : Fin k → Sides.{u}) :
    onPresentation p x C = sides p x := by
  unfold onPresentation sides
  congr 1
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.1,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,fun j => False.elim j.property,fun j => False.elim j.property⟩, rfl⟩

theorem uniform (p : Lattice k → ℕ) (x : Inputs.{u} k) (C : Fin k → Sides.{u}) :
    Presents (onPresentation p x C) (extension p x) := by
  rw [onPresentation_eq]
  exact evaluates p x

theorem admitted (p : Lattice k → ℕ) : Admitted (extension.{u} p) := by
  cases k with
  | zero =>
    let n : Lattice 0 := fun i => Fin.elim0 i
    have e : extension.{u} p = (fun _ => (p n : Surreal.{u})) := by
      funext x
      rw [show x = point n from funext fun i => Fin.elim0 i]
      exact on_grid p n
    rw [e]
    exact ⟨.literal _⟩
  | succ k =>
    let prev (i : Primitive.{u}) := Classical.choice (ground_admitted i)
    have ev (x : Inputs.{u} (k+1)) : Presents (cuts (left p) (right p) x) (extension p x) := by
      rw [cuts_eq]
      exact evaluates p x
    exact ⟨.adj (ar := arity) (G := ground) prev
      ⟨left p,right p,fun x => (ev x).1,fun x => inverse_domination (ev x)⟩⟩

theorem natural_grid (p : Lattice k → ℕ) :
    ∃ f : Op.{u} k, Admitted f ∧ (∀ n, f (point n) = p n) ∧
      (∀ x, (¬ ∃ n, point n = x) → f x = 0) ∧
      ∀ x γ, length (f x) < eps γ :=
  ⟨extension p,admitted p,on_grid p,off_grid p,epsilon_output p⟩

end Dissertation.Phase2.Compounds.Grid
