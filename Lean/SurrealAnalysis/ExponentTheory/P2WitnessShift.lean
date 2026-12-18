import SurrealAnalysis.ExponentTheory.P2WitnessTheory

/-! The exponent graph, the two comparison clauses and the common
shift on actual epsilon trees. The exponential interpretation is
irrelevant for all formulas in this file. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language Dissertation.B060 Dissertation.SurdReview
open Dissertation.Phase2.Cuesta Hull
variable {α : Type*} {γ : Ordinal.{u}}

def C (x z r : T α) : L.Formula α :=
  (lt (om (neg r)) (times x (om z))) ⊓ (lt (times x (om z)) (om r))

def bound (x z r : T α) : L.Formula α := (lt zero r).imp (C x z r)

def common (x z : T α) : L.Formula α :=
  (bound (x.relabel Sum.inl) (z.relabel Sum.inl) (.var (.inr (0 : Fin 1)))).iAlls id

theorem bound_qf (x z r : T α) : (bound x z r).IsQF :=
  (lt_qf _ _).imp ((lt_qf _ _).inf (lt_qf _ _))

theorem common_iff {M : Type*} [LinearOrderedField M] [Ops M] (p : α → M) (x z : T α) :
    (common x z).Realize p ↔ ∀ r : M, 0 < r →
    Ops.W (-r) < x.realize p * Ops.W (z.realize p) ∧
      x.realize p * Ops.W (z.realize p) < Ops.W r := by
  rw [common,Formula.realize_iAlls]
  simp only [bound,C,Formula.realize_imp,Formula.realize_inf,run_lt,run_zero,run_neg,
    run_om,run_times,Term.realize_var,Term.realize_relabel,id_eq,Sum.elim_inr,
    Function.comp_def,Sum.elim_inl]
  exact ⟨fun h r => h (fun _ => r),fun h r => h (r 0)⟩

def fieldOps (E : epsField γ → epsField γ) : Ops (epsField γ) := ⟨E,W⟩

theorem leading_iff (x y : epsField γ) :
    Leading W x y ↔ Dissertation.LeaderGraph.Leader x.val y.val := by
  refine Iff.trans ?_ (Dissertation.LeaderGraph.tree_graph (Delay.eps_limit γ)
    x.property y.property)
  have ab : |x.val| = (|x| : epsField γ).val := by
    rw [abs_eq_max_neg,abs_eq_max_neg]
    rfl
  rw [Dissertation.LeaderGraph.Graph,ab]
  have z : x ≠ 0 ↔ x.val ≠ 0 := not_congr Subtype.ext_iff
  exact and_congr z ⟨fun h t ht => h ⟨t,ht⟩,fun h t => h _ t.property⟩

theorem leader (x : epsField γ) (h : x ≠ 0) :
    ∃ y : epsField γ, Leading W x y ∧ y.val = ind x.val ∧ length y.val ≤ length x.val := by
  have p : x.val ≠ 0 := fun e => h (Subtype.ext e)
  have k : Dissertation.LeaderGraph.Leader x.val (ind x.val) := ind_spec p
  have l := Dissertation.LeaderGraph.leader_bound k
  have b := l.1.trans l.2
  exact ⟨⟨_,b.trans_lt x.property⟩,(leading_iff _ _).mpr k,rfl,b⟩

theorem tau_tree (E : epsField γ → epsField γ) :
    letI := fieldOps E
    epsField γ ⊨ tau := by
  letI := fieldOps E
  apply tau_iff.mpr
  intro x
  by_cases h : x = 0
  · exact ⟨0,fun q => False.elim (q h)⟩
  obtain ⟨y,k,_⟩ := leader x h
  exact ⟨y,fun _ => k⟩

theorem graph_diagram (E : epsField γ → epsField γ) (x y : epsField γ) :
    letI := fieldOps E
    Formula.equivSentence (ψ (.var x) (.var y)) ∈ L.elementaryDiagram (epsField γ) ↔
      x ≠ 0 ∧ y.val = ind x.val := by
  letI := fieldOps E
  rw [named_iff,psi_iff]
  change Leading W x y ↔ _
  rw [leading_iff]
  constructor
  · intro a
    have p := Dissertation.LeaderGraph.leader_ne a
    exact ⟨fun e => p (congrArg Subtype.val e),((ind_eq_iff p).mpr a).symm⟩
  · rintro ⟨p,h⟩
    exact (ind_eq_iff (fun e => p (Subtype.ext e))).mp h.symm

theorem named_W (E : epsField γ → epsField γ) (x y : epsField γ) :
    letI := fieldOps E
    Formula.equivSentence (entry (L := L) FunctionSymbol.omega x y) ∈
      L.elementaryDiagram (epsField γ) ↔ W x = y := by
  letI := fieldOps E
  exact table _ _ _

end Dissertation.Phase2.Witness.Omega
