import SurrealAnalysis.Paths.P2PathCompare

/-! Select a nonincreasing subsequence of initial terms by minimizing
support positions in successive tails. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open NormalForm Cuesta Signs.Atomic Compounds.Exponential
open scoped Dissertation.Phase2.Cuesta
local notation "Atom" => LogAtomic logValue
variable {x y z : Surreal.{u}} {d : Surreal.{u} → Surreal.{u}}
variable {P : Branch x} {Q : Branch y} {i : ℕ}

open Truncations Dissertation.GeneralRank
variable {f : Surreal.{u} → Ordinal.{u}}

theorem term_order {e b : Scale.{u}} (l : e ∈ Scale.active x) (r : b ∈ Scale.active x) :
    Dom (Scale.term x e) (Scale.term x b) ↔ e.val ≤ b.val := by
  constructor
  · intro k
    exact le_of_not_gt fun t => Scale.smaller t
      ((Scale.term_dom l).trans (k.trans (Scale.size_of_term _ _)))
  intro k
  exact (Scale.size_of_term _ _).trans ((posDom e.pos.le k).trans (Scale.term_dom r))

theorem same_term (a : y ∈ terms x) (b : z ∈ terms x) (l : Dom y z) (r : Dom z y) :
    y = z := by
  obtain ⟨⟨e,u⟩,rfl⟩ := a
  obtain ⟨⟨s,v⟩,rfl⟩ := b
  have eq := Scale.ext_val (((term_order u v).mp l).antisymm ((term_order v u).mp r))
  subst e
  rfl

theorem best (A : ℕ → Branch x) (n : ℕ) :
    ∃ i ≥ n, ∀ j ≥ n, Dom ((A j).val 0) ((A i).val 0) := by
  choose e he using fun i => (A i).property.1
  let wf := (wellFounded_lt (α := Ordinal.{u})).onFun (f := fun i => (position x (e i)).val)
  obtain ⟨i,a,b⟩ := wf.has_min (Set.Ici n) ⟨n,Set.mem_Ici.mpr le_rfl⟩
  refine ⟨i,a,fun j t => ?_⟩
  rw [← he j,← he i]
  exact (term_order (e j).property (e i).property).mpr
    (le_of_not_gt fun l => b j t ((position_lt _ _).mpr l))

theorem select_terms (A : ℕ → Branch x) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ j, Dom ((A j).val 0) ((A (g 0)).val 0)) ∧
      ∀ i j, i ≤ j → Dom ((A (g j)).val 0) ((A (g i)).val 0) := by
  choose b h k using best A
  let g : ℕ → ℕ := Nat.rec (b 0) (fun _ i => b (i+1))
  have s : StrictMono g := strictMono_nat_of_lt_succ fun n => h (g n+1)
  refine ⟨g,s,fun j => k 0 j (Nat.zero_le _),?_⟩
  rintro (_|i) j l
  · exact k 0 _ (Nat.zero_le _)
  exact k (g i+1) _ (s (show i < j from l))

theorem last_minimum (r : IsRank (Strict (expRelated candidate)) f)
    (m : y ∈ terms x) (u : f (ell y) = f x) (n : z ∈ terms x) : Dom y z := by
  have t := ranks native_data r m
  obtain ⟨e,l,rfl,w⟩ := last native_data r m (t.2.antisymm (u ▸ t.1))
  obtain ⟨⟨s,v⟩,rfl⟩ := n
  exact (term_order l v).mpr (w s v)

end Dissertation.Phase2.Paths
