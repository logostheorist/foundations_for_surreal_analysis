import SurrealAnalysis.Hulls.P2WitnessStages

/-! Proposition O. The iterated field from rational inputs is
contained in the empty hull. Delayed witnesses are still missed by
this hull under the cited first epsilon field's real closedness. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Hull
open Dissertation.SurdReview Dissertation.B060 Dissertation.Selectors
open Dissertation.Phase2.Signs.Facts Ordinal
open scoped Dissertation.Phase2.Cuesta

def outputs (G : Operations.{u}) (A : Subfield Surreal.{u}) : Set Surreal.{u} :=
  {y | ∃ i x, (∀ j, x j ∈ A) ∧ G.eval i x = y}

def rationalStage (G : Operations.{u}) : ℕ → Subfield Surreal.{u}
  | 0 => Subfield.closure (Set.range fun q : ℚ => (q : Surreal))
  | n+1 => Subfield.closure ((rationalStage G n : Set Surreal) ∪ outputs G (rationalStage G n))

variable {G : Operations.{u}} {A : Subfield Surreal.{u}}

theorem rational_le (h : Preserved G A) (n : ℕ) : rationalStage G n ≤ A := by
  induction n with
  | zero =>
    rw [rationalStage,Subfield.closure_le]
    rintro _ ⟨q,rfl⟩
    exact SubfieldClass.ratCast_mem _ _
  | succ n ih =>
    rw [rationalStage,Subfield.closure_le]
    rintro _ (a|⟨i,x,p,rfl⟩)
    · exact ih a
    exact h i x (fun j => ih (p j))

theorem rational_in_hull (h : Admissible G A) :
    (⨆ n, rationalStage G n) ≤ hull G A ∅ :=
  iSup_le (rational_le (least h (Set.empty_subset _)).1.2.2.2.2)

inductive Delayed (γ : Ordinal.{u}) : Type u where
  | unit
  | J
  | D
  | literal (i : (eps γ).toType)

def delayArity (γ : Ordinal.{u}) : Delayed γ → ℕ
  | .literal _ => 0
  | _ => 1

def delayOps (γ : Ordinal.{u}) : Operations.{u} :=
  ⟨Delayed γ,delayArity γ,fun i => match i with
    | .unit => fun x => step (x (0 : Fin 1))
    | .J => fun x => Delay.J (eps γ) (x (0 : Fin 1))
    | .D => fun x => Delay.D (eps γ) (x (0 : Fin 1))
    | .literal i => fun _ => Ordinal.toSurreal (Ordinal.typein (α := (eps γ).toType) (· < ·) i)⟩

abbrev epsField (γ : Ordinal.{u}) := epsilonField (eps_omega_fixed γ)

theorem delay_preserves {γ δ : Ordinal.{u}} (p : γ ≤ δ) :
    Preserved (delayOps γ) (epsField δ) := by
  intro i x _
  change Delayed γ at i
  cases i with
  | unit =>
    change step _ ∈ epsField δ
    unfold step
    split
    · exact Subfield.zero_mem _
    · exact Subfield.one_mem _
  | J =>
    change 1 - Delay.D (eps γ) _ ∈ epsField δ
    exact Subfield.sub_mem _ (Subfield.one_mem _) (Delay.output _ _ _)
  | D => exact Delay.output _ _ _
  | literal i =>
    change length (Ordinal.toSurreal (Ordinal.typein (α := (eps γ).toType) (· < ·) i)) < eps δ
    rw [length_ordinal]
    exact (Ordinal.typein_lt_self i).trans_le ((phi_normal 1).monotone p)

theorem delay_omitted {γ δ : Ordinal.{u}} (h : γ < δ) (a : RealClosed (epsField γ)) :
    (hull (delayOps γ) (epsField δ) ∅ ≤ epsField γ) ∧
    (∀ x ∈ hull (delayOps γ) (epsField δ) ∅, Delay.D (eps γ) x ≠ 1) ∧
    (∃ x ∈ epsField δ, Delay.D (eps γ) x = 1) := by
  have le : epsField γ ≤ epsField δ := fun _ e =>
    LT.lt.trans (show length _ < eps γ from e) ((phi_normal 1).strictMono h)
  have p : hull (delayOps γ) (epsField δ) ∅ ≤ epsField γ :=
    sInf_le (show epsField γ ∈ eligible (delayOps γ) (epsField δ) ∅ from
      ⟨le,Set.empty_subset _,a,tree_initial (mem_epsilonField _),delay_preserves le_rfl⟩)
  exact ⟨p,fun _ hx => (Delay.off (Delay.eps_limit γ) (p hx)).trans_ne zero_ne_one,
    Ordinal.toSurreal (eps γ),by
      rw [mem_epsilonField,length_ordinal]
      exact (phi_normal 1).strictMono h,Delay.at_boundary _⟩

end Dissertation.Phase2.Witness.Hull
