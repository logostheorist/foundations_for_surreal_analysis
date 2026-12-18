import SurrealAnalysis.Ranks.P2SignRanks
import SurrealAnalysis.Trees.P2SignLanguage

/-! Syntactic aggregation of displayed term ranks. The treatment of
finite-arity term functions is an explicit parameter. -/

noncomputable section
universe u v
namespace Dissertation.Phase2.Signs.Ranks
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview

open FirstOrder FirstOrder.Language

variable {L : Language.{u,u}} {α : Type v}

abbrev TermCosts (L : Language.{u,u}) (α : Type v) :=
  ∀ n : ℕ, L.Term (α ⊕ Fin n) → Rank.{u}

def formulaCost (r : TermCosts L α) : ∀ {n}, L.BoundedFormula α n → Rank.{u}
  | _, .falsum => 0
  | n, .equal s t => max (r n s) (r n t)
  | n, .rel _ ts => ⨆ i, r n (ts i)
  | _, .imp p q => max (formulaCost r p) (formulaCost r q)
  | _, .all p => formulaCost r p

def theoryCost (r : TermCosts L Empty) (T : L.Theory) :=
  ⨆ p : T, formulaCost r p.val

theorem formulaCost_le (r : TermCosts L α) (a : Rank.{u})
    (h : ∀ n t, r n t ≤ a) {n} (p : L.BoundedFormula α n) : formulaCost r p ≤ a := by
  induction p with
  | falsum => exact bot_le
  | equal _ _ => exact max_le (h _ _) (h _ _)
  | rel _ _ => exact iSup_le (fun _ => h _ _)
  | imp _ _ l g => exact max_le l g
  | all _ l => exact l

theorem theoryCost_le (r : TermCosts L Empty) (T : L.Theory) (a : Rank.{u}) :
    theoryCost r T ≤ a ↔ ∀ p ∈ T, formulaCost r p ≤ a := by
  rw [theoryCost,iSup_le_iff]
  exact ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h p.val p.property⟩

def tupleCutoff {n : ℕ} (x : Fin n → Surreal.{u}) (g : Ordinal.{u}) : Prop :=
  (∀ i, length (x i) ≤ g) ∧ (omega0 ^ g = g → ∀ i, length (x i) < g)

end Dissertation.Phase2.Signs.Ranks
