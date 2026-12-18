import SurrealAnalysis.Witnesses.P2WitnessVeblen
import SurrealAnalysis.Cuts.BirthdayCuts

/-! Ordinary first-order satisfaction in one ambient set model, and
the induced structure on each closed strict birthday truncation. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
open Dissertation.B060 (length phi)
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]
  {b : B → Ordinal.{u}} {U T : Ordinal.{u}} {f : A ↪[L] B}

def ClosedAt (L : Language.{v,w}) {B : Type*} [L.Structure B]
    (b : B → Ordinal.{u}) (T : Ordinal.{u}) :=
  ∀ {n} (g : L.Functions n) (x : Fin n → B), (∀ i, b (x i) < T) →
    b (Structure.funMap g x) < T

def induced (h : ClosedAt L b T) : L.Substructure B :=
  ⟨{x | b x < T},fun g x hx => h g x hx⟩

theorem induced_whole (h : ClosedAt L b T) : Whole (induced h).subtype b T :=
  fun y => ⟨fun l => ⟨⟨y,l⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩

theorem term_mem (h : ClosedAt L b T) {α : Type*} (t : L.Term α) (x : α → B)
    (a : ∀ i, b (x i) < T) : b (t.realize x) < T :=
  t.realize_mem (S := induced h) x a

theorem term_agreement (f : A ↪[L] B) {α : Type*} (t : L.Term α) (x : α → A) :
    t.realize (f ∘ x) = f (t.realize x) := HomClass.realize_term f

theorem atomic_agreement (f : A ↪[L] B) {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (p : φ.IsAtomic) (x : α → A) (y : Fin n → A) :
    φ.Realize (f ∘ x) (f ∘ y) ↔ φ.Realize x y := p.isQF.realize_embedding f

theorem qf_agreement (f : A ↪[L] B) {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (p : φ.IsQF) (x : α → A) (y : Fin n → A) :
    φ.Realize (f ∘ x) (f ∘ y) ↔ φ.Realize x y := p.realize_embedding f

def Tree (U : Ordinal.{u}) := {x : Surreal.{u} // length x < U}

instance small_tree (U : Ordinal.{u}) : Small.{u} (Tree U) :=
  Dissertation.B025.stage_small {x | length x < U} U (fun _ h => h)

def birthday (x : Tree U) := length x.val

theorem tree_ceiling (u : 0 < U) : Ceiling (@birthday U) U :=
  ⟨u,fun x => x.property⟩

section TreeModel
variable [L.Structure (Tree U)]

theorem whole_tree_criterion (t : 0 < T) (tu : T ≤ U)
    (cl : ClosedAt L (@birthday U) T) :
    (Elementary (induced cl).subtype ↔ profile (@birthday U) (single (L := L)) T ≤ T) ∧
    (Elementary (induced cl).subtype ↔
      profile (@birthday U) (Set.univ : Set (Matrix L)) T ≤ T) :=
  singles_and_tuples (tree_ceiling (t.trans_le tu)) t (induced_whole cl)

theorem whole_tree_sufficient {Δ : Set (Matrix L)} (s : single ⊆ Δ) {r γ : Ordinal.{u}}
    (tu : phi (r+2) γ ≤ U) (cl : ClosedAt L (@birthday U) (phi (r+2) γ))
    (h : EpsilonBound (@birthday U) Δ U r) : Elementary (induced cl).subtype := by
  have p : 0 < phi (r+2) γ := Dissertation.B060.phi_pos
    (lt_of_lt_of_le (by norm_num : (0 : Ordinal.{u}) < 2) (Ordinal.le_add_left _ _)) γ
  exact sufficient (tree_ceiling (p.trans_le tu)) s h rfl tu (induced_whole cl)

end TreeModel

/-- An explicit common translation for a reduct with the same domains
and shared parameters. The translated valuations must agree on inclusion. -/
theorem definitional_transfer {L₀ : Language} [L₀.Structure A] [L₀.Structure B]
    (f₀ : A ↪ₑ[L₀] B) (p : ∀ n (φ : L.Formula (Fin n)) (x : Fin n → A),
      ∃ (k : ℕ) (ψ : L₀.Formula (Fin k)) (y : Fin k → A),
        (φ.Realize x ↔ ψ.Realize y) ∧ (φ.Realize (f ∘ x) ↔ ψ.Realize (f₀ ∘ y))) :
    Elementary f := by
  refine ⟨⟨f,?_⟩,fun _ => rfl⟩
  intro n φ x
  obtain ⟨k,ψ,y,a,b⟩ := p n φ x
  exact b.trans ((f₀.map_formula ψ y).trans a.symm)

end Dissertation.Phase2.Witness
