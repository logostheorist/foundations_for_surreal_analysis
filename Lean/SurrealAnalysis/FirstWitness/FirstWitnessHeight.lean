import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Supporting checks for the erratum frontispiece.
From the package root run
  lake build SurrealAnalysis.FirstWitness.FirstWitnessHeight

X is the carrier of a fixed set structure. C is a fiber or a class
restricted to X. A trace tests membership using the ambient predicate.
The family G includes all named operations, including constants (arity zero).
No particular surreal operation or truth predicate is assumed. -/

namespace Dissertation.FirstWitnessHeight
open Ordinal
universe u v w
variable {X : Type v} (b : X → Ordinal.{u}) (C : Set X)
variable {m : Ordinal.{u}}

/-- A minimum birthday gives a first strict cutoff, even when tied. -/
theorem trace (h : IsLeast (b '' C) m) (t : Ordinal.{u}) :
    (∃ x ∈ C, b x < t) ↔ m + 1 ≤ t := by
  rw [Ordinal.add_one_eq_succ, Order.succ_le_iff]
  constructor
  · rintro ⟨x,hx,hb⟩
    exact (h.2 ⟨x,hx,rfl⟩).trans_lt hb
  · intro hs
    obtain ⟨x,hx,e⟩ := h.1
    exact ⟨x,hx,e.trans_lt hs⟩

/-- A simplicity-least point gives a minimum if prefixes have no later birthday. -/
theorem representative {r : X} {isPrefix : X → X → Prop}
    (mono : ∀ a z, isPrefix a z → b a ≤ b z)
    (mem : r ∈ C) (simple : ∀ z ∈ C, isPrefix r z) (t : Ordinal.{u}) :
    (∃ x ∈ C, b x < t) ↔ b r < t :=
  ⟨fun ⟨x,hx,lt⟩ => (mono r x (simple x hx)).trans_lt lt,fun lt => ⟨r,mem,lt⟩⟩

/-- P can be a tuple space. Project the restricted relation onto
its parameter coordinates and compare with the ambient projection. -/
theorem projection {P : Type*} (A : Set P) (R : P → X → Prop) (t : Ordinal.{u}) :
    {a ∈ A | ∃ x, R a x ∧ b x < t} = {a ∈ A | ∃ x, R a x} ↔
      ∀ a ∈ A, (∃ x, R a x) → sInf (b '' {x | R a x}) < t := by
  constructor
  · intro e a ha h
    have p : a ∈ {a ∈ A | ∃ x, R a x ∧ b x < t} := e.symm ▸
      (show a ∈ {a ∈ A | ∃ x, R a x} from ⟨ha,h⟩)
    obtain ⟨x,hx,lt⟩ := p.2
    exact (csInf_le' (s := b '' {x | R a x}) ⟨x,hx,rfl⟩).trans_lt lt
  · intro h
    ext a
    constructor
    · rintro ⟨ha,x,hx,_⟩
      exact ⟨ha,x,hx⟩
    · rintro ⟨ha,x,hx⟩
      have ne : (b '' {x | R a x}).Nonempty := ⟨b x,x,hx,rfl⟩
      obtain ⟨y,hy,e⟩ := csInf_mem ne
      exact ⟨ha,y,hy,e.trans_lt (h a ha ⟨x,hx⟩)⟩

variable {I : Type w} {n : I → ℕ} (G : ∀ i, (Fin (n i) → X) → X)

def preserves (t : Ordinal.{u}) :=
  ∀ i a, (∀ j, b (a j) < t) → b (G i a) < t

inductive Term {k : ℕ} : ((Fin k → X) → X) → Prop
  | coord (j : Fin k) : Term (fun a => a j)
  | comp (i : I) (f : Fin (n i) → (Fin k → X) → X) :
      (∀ j, Term (f j)) → Term (fun a => G i (fun j => f j a))

theorem finite_terms {t : Ordinal.{u}} (h : preserves b G t)
    {k : ℕ} {F : (Fin k → X) → X} (hf : Term G F)
    (a : Fin k → X) (ha : ∀ j, b (a j) < t) : b (F a) < t := by
  induction hf with
  | coord j => exact ha j
  | comp i f _ ih => exact h i _ ih

/-- The ambient height U itself is eligible. There is no monotonicity
assumption on preservation, and the least eligible height may equal U. -/
theorem least_closed (h : IsLeast (b '' C) m) {U : Ordinal.{u}}
    (hb : ∀ x, b x < U) :
    ∃ t, IsLeast {s | s ≤ U ∧ (∃ x ∈ C, b x < s) ∧ preserves b G s} t ∧ m + 1 ≤ t := by
  let S := {s | s ≤ U ∧ (∃ x ∈ C, b x < s) ∧ preserves b G s}
  obtain ⟨z,hz,_⟩ := h.1
  have ne : S.Nonempty := ⟨U,le_rfl,⟨z,hz,hb z⟩,fun _ _ _ => hb _⟩
  have hm := csInf_mem ne
  exact ⟨sInf S,⟨hm,fun _ hy => csInf_le' hy⟩, (trace b C h _).mp hm.2.1⟩

#print axioms trace
#print axioms representative
#print axioms projection
#print axioms finite_terms
#print axioms least_closed
end Dissertation.FirstWitnessHeight
