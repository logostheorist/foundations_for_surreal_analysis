import SurrealAnalysis.Uniformity.P2CompoundUniform

/-! Global cofinality in the introduction. Evaluate terms on the slots
they actually use. The evaluation has no access to the rest of the cut. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Eval
open Dissertation.SurdReview Dissertation.SurdReview.Genetic

variable {n : ℕ}

structure SlotTerms (n : ℕ) where
  index : Type u
  mask : index → Mask n
  eval : ∀ i, Inputs.{u} n → ({j // (mask i).left j} → Surreal.{u}) →
    ({j // (mask i).right j} → Surreal.{u}) → Surreal.{u}

def SlotTerms.terms (T : SlotTerms.{u} n) : Terms.{u} n where
  index := T.index
  mask := T.mask
  value i x _ _ a := T.eval i x (fun j => (a.1 j).val) (fun j => (a.2 j).val)

def enlarge (x y z : Inputs.{u} n) (i : Fin n) : Sides.{u} :=
  ⟨insert (y i) (canonical (x i)).L, insert (z i) (canonical (x i)).R⟩

theorem enlarged_input {x y z : Inputs.{u} n} (l : ∀ i, y i < x i) (r : ∀ i, x i < z i) :
    SetInput (enlarge x y z) x := by
  have c := canonical_input x
  refine ⟨fun i => ⟨⟨?_,?_⟩,?_⟩,fun i => ?_,fun i => ?_⟩
  · rintro a (e|h)
    · exact e.symm ▸ l i
    exact h.2
  · rintro a (e|h)
    · exact e.symm ▸ r i
    exact h.2
  · exact fun a ha => (c.1 i).2 a ⟨fun t ht => ha.1 t (.inr ht),fun t ht => ha.2 t (.inr ht)⟩
  · haveI := c.2.1 i
    unfold enlarge
    exact small_insert _ _
  · haveI := c.2.2 i
    unfold enlarge
    exact small_insert _ _

theorem selected (T : SlotTerms.{u} n) (i : T.index) {x y z : Inputs.{u} n}
    (p : SetInput (enlarge x y z) x) :
    T.eval i x (fun j => y j.val) (fun j => z j.val) ∈ values T.terms p := by
  apply mem_values.mpr
  exact ⟨i,⟨fun j => ⟨y j.val,.inl rfl⟩,fun j => ⟨z j.val,.inl rfl⟩⟩,rfl⟩

theorem global_cofinality {L R : SlotTerms.{u} n} {f : Op.{u} n}
    (h : Uniform ⟨L.terms,R.terms⟩ f) {x y z : Inputs.{u} n}
    (l : ∀ i, y i < x i) (r : ∀ i, x i < z i) :
    (∀ i, L.eval i x (fun j => y j.val) (fun j => z j.val) < f x) ∧
    (∀ i, f x < R.eval i x (fun j => y j.val) (fun j => z j.val)) := by
  have p := enlarged_input l r
  have a := (h x _ p).1
  exact ⟨fun i => a.1 _ (selected L i p),fun i => a.2 _ (selected R i p)⟩

end Dissertation.Phase2.Compounds.Eval
