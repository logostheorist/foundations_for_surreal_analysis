import SurrealAnalysis.RecursiveBounds.Options

/-! A conditional finite-arity preservation result. No identification
of these option families with the dissertation's syntax is assumed. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B060
open scoped NaturalOps

abbrev Inputs (n : ℕ) := Fin n → Surreal.{u}

variable {n : ℕ} {I : Type u} {arity : I → ℕ}

theorem coord_le_mass (x : Inputs.{u} n) (i : Fin n) : length (x i) ≤ mass x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [mass]
    cases i using Fin.cases with
    | zero => exact le_self_nadd
    | succ j => exact le_nadd_left (ih (Fin.tail x) j)

/-- Simultaneous replacement of a nonempty set of used coordinates.
An unused variable needs no predecessor, even when its option set is empty. -/
def replaceSlots (x : Inputs.{u} n) (used : Fin n → Prop) [DecidablePred used]
    (v : Slots used (fun i => {y : Surreal.{u} // length y < length (x i)})) :
    Inputs.{u} n := fun i => if h : used i then (v ⟨i,h⟩).val else x i

theorem replace_shorter (x : Inputs.{u} n) (used : Fin n → Prop) [DecidablePred used]
    (v : Slots used (fun i => {y : Surreal.{u} // length y < length (x i)}))
    (someUsed : ∃ i, used i) : Shorter (replaceSlots x used v) x := by
  constructor
  · intro i
    unfold replaceSlots
    split
    next h => exact (v ⟨i,h⟩).property.le
    next => exact le_rfl
  · obtain ⟨i,h⟩ := someUsed
    exact ⟨i, by rw [replaceSlots,dif_pos h]; exact (v ⟨i,h⟩).property⟩

/-- Joint interpretation, including nullary operations for constants. -/
def JointClosed (G : ∀ i, Inputs.{u} (arity i) → Surreal.{u}) (T : Ordinal.{u}) :=
  ∀ i a, (∀ j, length (a j) < T) → length (G i a) < T

inductive TupleValue (G : ∀ i, Inputs.{u} (arity i) → Surreal.{u})
    (f : Inputs.{u} n → Surreal.{u}) (x : Inputs.{u} n) : Surreal.{u} → Prop
  | coord (i : Fin n) : TupleValue G f x (x i)
  | earlier {i : Fin n} {z} : length z < length (x i) → TupleValue G f x z
  | call {y} : Shorter y x → TupleValue G f x (f y)
  | apply (i : I) (a : Inputs.{u} (arity i)) :
      (∀ j, TupleValue G f x (a j)) → TupleValue G f x (G i a)
  | add {a b} : TupleValue G f x a → TupleValue G f x b → TupleValue G f x (a+b)
  | sub {a b} : TupleValue G f x a → TupleValue G f x b → TupleValue G f x (a-b)
  | mul {a b} : TupleValue G f x a → TupleValue G f x b → TupleValue G f x (a*b)
  | quotient {a b z} : TupleValue G f x a → TupleValue G f x b → b ≠ 0 →
      z*b = a → TupleValue G f x z

variable {G : ∀ i, Inputs.{u} (arity i) → Surreal.{u}} {f : Inputs.{u} n → Surreal.{u}}

theorem tuple_closed {x z} {T : Ordinal.{u}} (ht : omega0 ^ T = T)
    (field : FieldBounds T) (gen : JointClosed G T) (hx : mass x < T)
    (rec : ∀ y, Shorter y x → length (f y) < T)
    (v : TupleValue G f x z) : length z < T := by
  induction v with
  | coord i => exact (coord_le_mass x i).trans_lt hx
  | @earlier i _ l => exact l.trans ((coord_le_mass x i).trans_lt hx)
  | call l => exact rec _ l
  | apply i a _ ha => exact gen i a ha
  | add _ _ ha hb => exact (length_add_le _ _).trans_lt (nadd_lt_omega_fixed ht ha hb)
  | sub _ _ ha hb => exact sub_closed ht ha hb
  | mul _ _ ha hb => exact field.mul ha hb
  | quotient _ _ nz eq ha hb => exact field.div ha hb nz eq

structure TupleOptions (G : ∀ i, Inputs.{u} (arity i) → Surreal.{u})
    (f : Inputs.{u} n → Surreal.{u}) where
  L : Inputs.{u} n → Type u
  R : Inputs.{u} n → Type u
  left : ∀ x, L x → Surreal.{u}
  right : ∀ x, R x → Surreal.{u}
  evalL : ∀ x i, TupleValue G f x (left x i)
  evalR : ∀ x j, TupleValue G f x (right x j)
  lt : ∀ x i, left x i < f x
  gt : ∀ x j, f x < right x j
  simple : ∀ x t, (∀ i, left x i < t) → (∀ j, t < right x j) → length (f x) ≤ length t

theorem tuple_preserves (o : TupleOptions G f) (m : Ordinal.{u})
    (field : ∀ g, FieldBounds (phi (m+1) g)) (gen : ∀ g, JointClosed G (phi (m+1) g))
    (g : Ordinal.{u}) (x : Inputs.{u} n)
    (hx : ∀ i, length (x i) < phi ((m+1)+1) g) :
    length (f x) < phi ((m+1)+1) g := by
  have stage : ∀ y, length (f y) ≤ phi (m+1) (Order.succ (mass y)) := by
    intro y
    induction y using (tuple_wf n).induction with
    | h y ih =>
      let b := Order.succ (mass y)
      have small : ∀ z, TupleValue G f y z → length z < phi (m+1) b := by
        intro z v
        refine tuple_closed (height_fixed m b) (field b) (gen b)
          ((Order.lt_succ _).trans_le (phi_normal _).le_apply) ?_ v
        intro w hw
        exact (ih w hw).trans_lt ((phi_normal _).strictMono (Order.succ_lt_succ (mass_lt hw)))
      exact birth_of_simplest (o.left y) (o.right y) (f y)
        (fun i j => (o.lt y i).trans (o.gt y j)) (o.simple y) _
        (fun i => small _ (o.evalL y i)) (fun j => small _ (o.evalR y j))
  have h := height_fixed (m+1) g
  have lim : IsLimit (phi ((m+1)+1) g) := by
    have hp := phi_pos (Ordinal.succ_pos (m+1)) g
    rw [← h]
    exact isLimit_opow_left isLimit_omega0 hp.ne'
  exact (stage x).trans_lt (((phi_normal (m+1)).strictMono
    (lim.succ_lt (mass_small h hx))).trans_eq (phi_fixed (Order.lt_succ (m+1)) g))

end Dissertation.SurdReview
