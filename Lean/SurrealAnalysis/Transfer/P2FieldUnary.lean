import SurrealAnalysis.Transfer.P2FieldSections

/-! Unary consequences of definable choice. Each set here is constructed
in the same ordered-field graph language as the finite system. -/
noncomputable section
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language Set
open scoped Classical
variable {I : Type} {f : ℝ → ℝ}

theorem quantify {P : (I → ℝ) → ℝ → Prop}
    (h : Express (fun v : I ⊕ Unit → ℝ => P (v ∘ Sum.inl) (v (.inr ())))) :
    Express (fun v => ∃ x, P v x) := by
  obtain ⟨φ,k⟩ := h
  refine ⟨φ.iExs id,fun v => ?_⟩
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨p,a⟩
    exact ⟨p (), (k _).mp a⟩
  rintro ⟨x,a⟩
  exact ⟨fun _ => x,(k _).mpr a⟩

theorem all_vars {P : (I → ℝ) → ℝ → Prop}
    (h : Express (fun v : I ⊕ Unit → ℝ => P (v ∘ Sum.inl) (v (.inr ())))) :
    Express (fun v => ∀ x, P v x) := by
  simpa only [not_exists,not_not] using (quantify (P := fun v x => ¬ P v x) h.neg).neg

theorem Graph.fibre (a : Graph f) :
    Express (fun v : Fin 3 → ℝ => v 1 < v 0 ∧ f (v 0) = v 2) :=
  (less 1 0).and (a.at_vars 0 2)

theorem Graph.image (a : Graph f) :
    Express (fun v : Fin 2 → ℝ => ∃ t, v 1 < t ∧ f t = v 0) := by
  apply quantify
  exact (less (I := Fin 2 ⊕ Unit) (.inl 1) (.inr ())).and (a.at_vars (I := Fin 2 ⊕ Unit) (.inr ()) (.inl 0))

theorem Graph.same (a : Graph f) (i j : I) :
    Express (fun v => f (v i) = f (v j)) := by
  have e : Express (fun v : I → ℝ => ∃ z, f (v i) = z ∧ f (v j) = z) := by
    apply quantify
    exact (a.at_vars (I := I ⊕ Unit) (.inl i) (.inr ())).and (a.at_vars (I := I ⊕ Unit) (.inl j) (.inr ()))
  have r : ∀ x y : ℝ, (∃ z, x = z ∧ y = z) ↔ x = y := by simp [eq_comm]
  simpa only [r] using e

theorem Graph.locus (a : Graph f) :
    Express (fun v : Unit → ℝ => LocallyConstant f (v ())) := by
  unfold LocallyConstant
  apply quantify
  apply quantify
  let x : (Unit ⊕ Unit) ⊕ Unit := .inl (.inl ())
  let i : (Unit ⊕ Unit) ⊕ Unit := .inl (.inr ())
  let j : (Unit ⊕ Unit) ⊕ Unit := .inr ()
  refine (less i x).and ((less x j).and ?_)
  apply all_vars
  have r := ((less (I := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) (.inl i) (.inr ())).and (less (I := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) (.inr ()) (.inl j))).and
    (a.same (I := ((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit) (.inr ()) (.inl x)).neg
  simpa only [not_and,not_not,mem_Ioo,Function.comp_apply, and_imp] using r.neg

end Dissertation.Phase2.Witness.Naturals
