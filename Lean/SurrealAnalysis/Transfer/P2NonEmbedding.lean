import SurrealAnalysis.Transfer.P2WitnessModels

/-! The ultrapower of the designated tree contains a marked point above
all numerals. No embedding into the intended expansion can exist. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language Filter ClusterH
open scoped Dissertation.Phase2.Cuesta

def beyond (n : ℕ) : language.{u}.Formula (Fin 1) :=
  let x := Term.var (L := language) (0 : Fin 1)
  let c : language.Term (Fin 1) := .func ⟨Expr.nat n⟩ (fun i => Fin.elim0 i)
  Term.equal (.func mark (fun _ => x)) (.func one (fun i => Fin.elim0 i)) ⊓
    binary.formula ![c,x]

theorem beyond_qf (n : ℕ) : (beyond.{u} n).IsQF :=
  BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
    (BoundedFormula.IsAtomic.rel _ _).isQF

theorem beyond_iff {K : Type v} [LinearOrderedField K] (n : ℕ) (x : K) :
    (beyond.{u} n).Realize (fun _ => x) ↔ B064.mark 1 x = 1 ∧ (n : K) < x := by
  unfold beyond
  dsimp only
  rw [Formula.realize_inf,Formula.realize_equal,Formula.realize_rel]
  change B064.mark 1 x = ((1 : ℕ) : K) ∧ (n : K) < x ↔ _
  rw [Nat.cast_one]

abbrev larger := Power (fine ℕ) base.{u}

theorem larger_models : larger.{u} ⊨ language.{u+1}.completeTheory base.{u} ∧
    larger.{u} ⊨ trueFragment language.{u+1} base.{u} :=
  ⟨((diag _ _ (fine ℕ)).theory_model_iff _).mp model_completeTheory,
    ((diag _ _ (fine ℕ)).theory_model_iff _).mp (self_fragment _ _)⟩

theorem unlimited_mark : ∃ x : larger.{u}, ∀ n, (beyond.{u+1} n).Realize (fun _ => x) := by
  refine ⟨(fun m : ℕ => (m : base.{u})),fun n => ?_⟩
  apply (Ultraproduct.realize_formula_cast (u := fine ℕ) (M := fun _ => base.{u})
    (beyond.{u+1} n) (fun _ m => (m : base.{u}))).mpr
  exact (above (n+1)).mono fun m p => (beyond_iff _ _).mpr
    ⟨(mark_iff _).mpr ⟨m,rfl⟩,Nat.cast_lt.mpr p⟩

theorem no_embedding : ¬ Nonempty (larger.{u} ↪[language.{u+1}] Surreal.{u}) := by
  rintro ⟨f⟩
  obtain ⟨x,h⟩ := unlimited_mark.{u}
  have k (n : ℕ) : B064.mark 1 (f x) = 1 ∧ (n : Surreal.{u}) < f x := by
    apply (beyond_iff.{u+1} _ _).mp
    have a := (qf_agreement f (beyond_qf n) (fun _ => x) default).mpr (h n)
    rw [Unique.eq_default (f ∘ (default : Fin 0 → larger.{u}))] at a
    exact a
  obtain ⟨n,e⟩ := (mark_iff _).mp (k 0).1
  exact (k n).2.ne e.symm

end Dissertation.Phase2.Witness.Naturals
