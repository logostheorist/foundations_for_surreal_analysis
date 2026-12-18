import SurrealAnalysis.Preimages.P2Selected

/-! Proposition Y. Budget the designated equations only, using joint
term evaluation. The field axioms enter on the epsilon trees. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Selection
open FirstOrder FirstOrder.Language Dissertation.Witness
open Dissertation.B060 Dissertation.SurdReview Ordinal _root_.Order
variable {L : Language.{u,u}} [L.Structure Surreal.{u}] (s : Scheme L)

def preBudget (c : Covers s Surreal.{u}) (t : Ordinal.{u}) :=
  ⨆ g : s.S, ⨆ y : Tree t, succ (height (tuple length)
    (fun z => g.val.term.realize z = y.val) (c _ g.property y.val))

theorem simultaneous (c : Covers s Surreal.{u}) (start : Ordinal.{u}) :
    ∃ T > start, omega0 ^ T = T ∧ ∃ h : ClosedAt L length T, Covers s (induced h) := by
  obtain ⟨T,l,e,lim,budget⟩ := fixed_budget (fun t => max (opBudget L t) (preBudget s c t)) start
  have p := (Ordinal.zero_le _).trans_lt l
  have cl : ClosedAt L length T := by
    intro n g x k
    let t := succ (tuple length x)
    have h : t < T := lim.succ_lt ((tuple_lt p).mpr k)
    let z : Fin n → Tree t := fun i => ⟨x i,
      (Ordinal.le_iSup (fun j => length (x j)) i).trans_lt (lt_succ _)⟩
    have b : opBudget L t ≤ T := (le_max_left _ _).trans (budget t h)
    unfold opBudget at b
    exact succ_le_iff.mp (under (under (under b n) g) z)
  refine ⟨T,l,e,cl,?_⟩
  intro g a y
  let t := succ (length y.val)
  have b : preBudget s c t ≤ T := (le_max_right _ _).trans (budget t (lim.succ_lt y.property))
  unfold preBudget at b
  have k := succ_le_iff.mp (under (under b ⟨g,a⟩) ⟨y.val,lt_succ _⟩)
  obtain ⟨z,hz⟩ := (inside (tuple_whole (induced_whole cl) p g.arity) _ _).mp k
  refine ⟨z,(induced cl).subtype.injective ?_⟩
  rw [← term_agreement]
  exact hz

theorem high_models (c : Covers s Surreal.{u}) (v : Valid s Surreal.{u})
    (field : ∀ T : Ordinal.{u}, omega0 ^ T = T → ∀ h : ClosedAt L length T,
      (induced h) ⊨ s.field) (start : Ordinal.{u}) :
    ∃ T > start, omega0 ^ T = T ∧ ∃ h : ClosedAt L length T, (induced h) ⊨ axioms s := by
  obtain ⟨T,l,e,h,a⟩ := simultaneous s c start
  exact ⟨T,l,e,h,(test s (induced h).subtype v (field T e h)).mpr a⟩

theorem ambient (c : Covers s Surreal.{u}) (v : Valid s Surreal.{u})
    (field : ∀ T : Ordinal.{u}, omega0 ^ T = T → ∀ h : ClosedAt L length T,
      (induced h) ⊨ s.field) : Surreal.{u} ⊨ axioms s :=
  (ae_heights (shape s)).mpr (high_models s c v field)

end Dissertation.Phase2.Witness.Selection
