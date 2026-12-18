import SurrealAnalysis.Theories.P2WitnessDiagram
import SurrealAnalysis.Exponential.GraphComparison

/-! Whole trees for specified AE sentences. The universe of the
language is one level below the ambient surreal numbers. The strict
tree is small at each ordinal height, so the supremum in budget
requires no extra boundedness premise. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
open Dissertation.B060 Dissertation.SurdReview Ordinal _root_.Order
variable {L : Language.{u,u}} [L.Structure Surreal.{u}]
  {S : L.Theory}

def selectMatrix (ae : ∀ σ ∈ S, IsAE σ) (σ : S) : Matrix L :=
  (ae σ σ.property).choose

omit [L.Structure Surreal.{u}] in
theorem selected (ae : ∀ σ ∈ S, IsAE σ) (σ : S) :
    (selectMatrix ae σ).formula.IsQF ∧ σ.val = sentence (selectMatrix ae σ) :=
  (ae σ σ.property).choose_spec

def opBudget (L : Language.{u,u}) [L.Structure Surreal.{u}] (t : Ordinal.{u}) :=
  ⨆ n, ⨆ g : L.Functions n, ⨆ x : Fin n → Tree t,
    succ (length (Structure.funMap g (Subtype.val ∘ x)))

def witnessBudget (ae : ∀ σ ∈ S, IsAE σ) (m : Surreal.{u} ⊨ S) (t : Ordinal.{u}) :=
  ⨆ σ : S, ⨆ x : Fin (selectMatrix ae σ).params → Tree t,
    succ (least length (selectMatrix ae σ) (Subtype.val ∘ x)
      ((sentence_iff _).mp ((selected ae σ).2 ▸
        ((Theory.model_iff _).mp m _ σ.property)) _))

theorem fixed_budget (F : Ordinal.{u} → Ordinal.{u}) (start : Ordinal.{u}) :
    ∃ T > start, omega0 ^ T = T ∧ IsLimit T ∧ ∀ t < T, F t ≤ T := by
  let f : ℕ → Ordinal.{u} :=
    Nat.rec start (fun _ t => max (succ t) (max (⨆ s : Set.Iio t, F s.val) (omega0 ^ t)))
  have e (n : ℕ) : f (n+1) = max (succ (f n)) (max (⨆ s : Set.Iio (f n), F s.val) (omega0 ^ f n)) := rfl
  have m (n : ℕ) := (e n).symm.le.trans (Ordinal.le_iSup f (n+1))
  have norm := isNormal_opow one_lt_omega0.{u}
  have fixed : omega0 ^ iSup f = iSup f := by
    apply le_antisymm _ norm.le_apply
    rw [norm.map_iSup]
    exact Ordinal.iSup_le fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (m n))
  refine ⟨iSup f,(lt_succ (f 0)).trans_le ((le_max_left _ _).trans (m 0)),
    fixed,Dissertation.GraphComparison.epsilon_limit fixed,?_⟩
  intro t h
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup.mp h
  exact (@Ordinal.le_iSup _ (fun s : Set.Iio (f n) => F s.val)
    (Ordinal.small_Iio (f n)) ⟨t,hn⟩).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (m n)))

theorem under {ι : Type*} [Small.{u} ι] {f : ι → Ordinal.{u}} {T : Ordinal.{u}}
    (p : iSup f ≤ T) (i : ι) : f i ≤ T := (Ordinal.le_iSup f i).trans p

theorem ae_heights (ae : ∀ σ ∈ S, IsAE σ) :
    Surreal.{u} ⊨ S ↔ ∀ t : Ordinal.{u}, ∃ T > t, omega0 ^ T = T ∧
      ∃ h : ClosedAt L length T, (induced h) ⊨ S := by
  constructor
  · intro ambient t
    let F (s : Ordinal.{u}) := max (opBudget L s) (witnessBudget ae ambient s)
    obtain ⟨T,l,e,lim,budget⟩ := fixed_budget F t
    have p : 0 < T := (Ordinal.zero_le t).trans_lt l
    have cl : ClosedAt L length T := by
      intro n g x k
      let s := succ (tuple length x)
      have h : s < T := lim.succ_lt ((tuple_lt p).mpr k)
      let z : Fin n → Tree s := fun i => ⟨x i,
        (Ordinal.le_iSup (fun j => length (x j)) i).trans_lt (lt_succ _)⟩
      have b : opBudget L s ≤ T := (le_max_left _ _).trans (budget s h)
      unfold opBudget at b
      exact succ_le_iff.mp (under (under (under b n) g) z)
    refine ⟨T,l,e,cl,(Theory.model_iff _).mpr ?_⟩
    intro a ha
    let σ : S := ⟨a,ha⟩
    let q := selectMatrix ae σ
    have actual : Surreal.{u} ⊨ sentence q :=
      (selected ae σ).2 ▸ ((Theory.model_iff _).mp ambient a ha)
    change (induced cl) ⊨ σ.val
    rw [(selected ae σ).2]
    apply matrix_down (induced cl).subtype (selected ae σ).1 _ actual
    intro x _
    let y := (induced cl).subtype ∘ x
    let s := succ (tuple length y)
    have h : s < T := lim.succ_lt ((tuple_lt p).mpr fun i => (x i).property)
    let z : Fin q.params → Tree s := fun i => ⟨y i,
      (Ordinal.le_iSup (fun j => length (y j)) i).trans_lt (lt_succ _)⟩
    have b : witnessBudget ae ambient s ≤ T := (le_max_right _ _).trans (budget s h)
    have r := (sentence_iff _).mp actual y
    apply (inside (tuple_whole (induced_whole cl) p q.outputs) (Sat q y) r).mp
    unfold witnessBudget at b
    exact succ_le_iff.mp (under (under b σ) z)
  intro stages
  rw [Theory.model_iff]
  intro σ k
  obtain ⟨q,hq,rfl⟩ := ae σ k
  apply (sentence_iff q).mpr
  intro x
  obtain ⟨T,l,_,cl,m⟩ := stages (tuple length x)
  have p := (Ordinal.zero_le _).trans_lt l
  obtain ⟨z,rfl⟩ := (tuple_whole (induced_whole cl) p q.params x).mp l
  obtain ⟨y,r⟩ := (sentence_iff q).mp ((Theory.model_iff _).mp m _ k) z
  exact ⟨_,(sat_agreement _ hq z y).mpr r⟩

end Dissertation.Phase2.Witness
