import SurrealAnalysis.Witnesses.P2WitnessCriterion
import SurrealAnalysis.Ancestors.Generators

/-! Addendum 10. Provisional profiles and the sufficient height.
Ordinal addition in the target is a+b, with a varying on the left. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
open Dissertation.B060 Dissertation.SurdReview
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]
  {d : B → Ordinal.{u}} {U T r : Ordinal.{u}} {f : A ↪[L] B} {Δ : Set (Matrix L)}

def Theta (d : B → Ordinal.{u}) (Δ : Set (Matrix L)) (a b γ : Ordinal.{u}) :=
  profile d Δ (phi b γ) ≤ phi (a+b) γ

def level (d : B → Ordinal.{u}) (Δ : Set (Matrix L)) (b γ : Ordinal.{u}) :=
  sInf {a | Theta d Δ a b γ}

theorem level_spec (c : Ceiling d U) (Δ : Set (Matrix L)) (b γ : Ordinal.{u}) :
    IsLeast {a | Theta d Δ a b γ} (level d Δ b γ) := by
  have h : Theta d Δ U b γ := (c.bound Δ _).trans ((Ordinal.le_add_right U b).trans
    ((index_bound (U+b)).trans ((phi_normal _).monotone (Ordinal.zero_le γ))))
  exact ⟨csInf_mem (s := {a | Theta d Δ a b γ}) ⟨U,h⟩,fun _ e => csInf_le' e⟩

theorem zero_test (d : B → Ordinal.{u}) (Δ : Set (Matrix L)) (b γ : Ordinal.{u}) :
    Theta d Δ 0 b γ ↔ profile d Δ (phi b γ) ≤ phi b γ := by
  simp only [Theta,zero_add]

theorem epsilon_test (d : B → Ordinal.{u}) (Δ : Set (Matrix L)) (a γ : Ordinal.{u}) :
    Theta d Δ a 1 γ ↔ profile d Δ (eps γ) ≤ phi (a+1) γ := Iff.rfl

def EpsilonBound (d : B → Ordinal.{u}) (Δ : Set (Matrix L)) (U r : Ordinal.{u}) :=
  ∀ δ, eps δ ≤ U → profile d Δ (eps δ) ≤ phi (r+1) δ

theorem fixed_bound (h : EpsilonBound d Δ U r) {γ : Ordinal}
    (eq : T = phi (r+2) γ) (u : T ≤ U) : profile d Δ T ≤ T := by
  have l : r+1 < r+2 := by
    rw [← one_add_one_eq_two,← add_assoc]
    exact Order.lt_succ _
  have k : 1 < r+2 := (Ordinal.le_add_left 1 r).trans_lt l
  have p : eps T = T := by rw [eq]; exact phi_fixed k _
  have q : phi (r+1) T = T := by rw [eq]; exact phi_fixed l _
  have z := h T (p.trans_le u)
  rwa [p,q] at z

theorem witnesses (c : Ceiling d U) (h : EpsilonBound d Δ U r) {γ : Ordinal}
    (eq : T = phi (r+2) γ) (u : T ≤ U) :
    ∀ q ∈ Δ, ∀ x : Fin q.params → B, tuple d x < T →
      (∃ y, Sat q x y) → ∃ y, Sat q x y ∧ tuple d y < T :=
  fun q hq x l p => (least_below p).mp
    ((profile_iff c).mp (fixed_bound h eq u) q hq x l p)

theorem sufficient (c : Ceiling d U) (s : single ⊆ Δ) (h : EpsilonBound d Δ U r)
    {γ : Ordinal} (eq : T = phi (r+2) γ) (u : T ≤ U) (whole : Whole f d T) :
    Elementary f := by
  have p : 0 < T := by
    rw [eq]
    exact phi_pos (lt_of_lt_of_le (by norm_num : (0 : Ordinal.{u}) < 2) (Ordinal.le_add_left _ _)) γ
  exact (criterion s c p whole).mpr (fixed_bound h eq u)

/-- A family may cover inhabited instances without defining a unique
choice. Only preservation and coverage are used. -/
theorem covering (c : Ceiling d U)
    (I : Matrix L → Type*) (g : ∀ q, I q → (Fin q.params → B) → Fin q.outputs → B)
    (closed : ∀ q ∈ Δ, ∀ i x, tuple d x < T → tuple d (g q i x) < T)
    (covers : ∀ q ∈ Δ, ∀ x : Fin q.params → B, (∃ y, Sat q x y) →
      ∃ i, Sat q x (g q i x)) : profile d Δ T ≤ T := by
  apply (profile_iff c).mpr
  intro q hq x l p
  obtain ⟨i,e⟩ := covers q hq x p
  exact (least_below p).mpr ⟨_,e,closed q hq i x l⟩

end Dissertation.Phase2.Witness
