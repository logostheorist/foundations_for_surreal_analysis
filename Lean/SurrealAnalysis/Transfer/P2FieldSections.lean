import SurrealAnalysis.Transfer.P2FieldGraph

/-! Convert ordinary definable choice on finite tuples to a graph for
each coordinate. The unmentioned names are assigned the parameter. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language
open scoped Classical
variable {I : Type u}

def Express (P : (I → ℝ) → Prop) :=
  ∃ φ : fieldGraph.Formula I, ∀ v, φ.Realize v ↔ P v

theorem Express.and {P Q : (I → ℝ) → Prop} (a : Express P) (b : Express Q) :
    Express (fun v => P v ∧ Q v) := by
  obtain ⟨φ,h⟩ := a
  obtain ⟨ψ,k⟩ := b
  exact ⟨φ ⊓ ψ,fun v => by rw [Formula.realize_inf,h,k]⟩

theorem Express.neg {P : (I → ℝ) → Prop} (a : Express P) :
    Express (fun v => ¬ P v) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨φ.not,fun v => by rw [Formula.realize_not,h]⟩

theorem less (i j : I) : Express (fun v => v i < v j) := by
  let r : fieldGraph.Relations 2 := (.lt 0 1,0)
  exact ⟨r.formula ![.var i,.var j],fun v => by rw [Formula.realize_rel]; rfl⟩

def Graph (f : ℝ → ℝ) := Express (fun v : Fin 2 → ℝ => f (v 0) = v 1)

theorem Graph.at_vars {f : ℝ → ℝ} (a : Graph f) (i j : I) :
    Express (fun v => f (v i) = v j) := by
  obtain ⟨φ,h⟩ := a
  exact ⟨φ.relabel ![i,j],fun v => by rw [Formula.realize_relabel,h]; rfl⟩

def FieldChoice : Prop := ∀ (J : Type u) [Finite J] (φ : fieldGraph.Formula (Unit ⊕ J)),
  (∀ t : ℝ, 0 < t → ∃ p : J → ℝ, φ.Realize (Sum.elim (fun _ => t) p)) →
  ∃ f : J → ℝ → ℝ, (∀ t : ℝ, 0 < t → φ.Realize (Sum.elim (fun _ => t) (fun i => f i t))) ∧
    ∀ i, Graph (f i)

theorem sections (c : FieldChoice.{u}) (S : Finset (Atom I))
    (h : ∀ t : ℝ, 0 < t → ∃ p, System S p t) :
    ∃ f : I → ℝ → ℝ, (∀ t > 0, System S (fun x => f x t) t) ∧ ∀ i, Graph (f i) := by
  let φ := graphSystem S
  let g := slotsFor φ
  obtain ⟨f,s,k⟩ := c _ (φ.relabel g) (by
    intro t p
    obtain ⟨v,q⟩ := (Formula.realize_iExs.mp ((projected_iff S t).mpr (h t p)))
    exact ⟨v,Formula.realize_relabel.mpr q⟩)
  let F := fun i (t : ℝ) => Sum.elim (fun _ => t) (fun j => f j t) (g (.inr i))
  refine ⟨F,?_,?_⟩
  · intro t p
    apply (graph_system S t _).mp
    have e : Sum.elim (fun _ : Unit => t) (fun x => F x t) =
        Sum.elim (fun _ : Unit => t) (fun j => f j t) ∘ g := by
      funext x
      cases x <;> rfl
    rw [e]
    exact Formula.realize_relabel.mp (s t p)
  intro i
  unfold F
  cases g (.inr i) with
  | inr j => exact k j
  | inl => exact ⟨Term.equal (.var 0) (.var 1),fun v => by rw [Formula.realize_equal]; rfl⟩

end Dissertation.Phase2.Witness.Naturals
