import SurrealAnalysis.Transfer.P2WitnessGate
import SurrealAnalysis.RecursiveBounds.P2SignAdmission

/-! Proposition M. Arity-uniform codes for the displayed ancestors.
The closure proof includes all finite terms, even the larger B050
grammar allowing quotients with globally nonvanishing denominator. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Delay
open Dissertation.SurdReview Dissertation.B060 Dissertation.Selectors
open Ordinal
open scoped Classical Dissertation.Phase2.Cuesta
local notation "ι" => Ordinal.toSurreal
local notation "E" => eps 0
local notation "H" => phi omega0 0

inductive Code : Type u where
  | test
  | predecessor
  | delay
  | literal (i : (eps.{u} 0).toType)
  | atIndex (i : (Order.succ (phi omega0 (0 : Ordinal.{u}))).toType)

def eval : Code.{u} → Surreal.{u} → Surreal.{u}
  | .test => step
  | .predecessor => J E
  | .delay => D E
  | .literal i => fun _ => ι (below E i)
  | .atIndex i => g (below (Order.succ H) i)

theorem genetic (i : Code.{u}) : Compounds.Syntax.Generated (liftOne (eval i)) := by
  cases i with
  | test => exact Compounds.Syntax.generated_step
  | predecessor => exact generated_J _
  | delay => exact generated_D _
  | literal i => exact .literal _
  | atIndex i => exact generated_g _

theorem initial_gap : eps.{u} 0 < H :=
  ((phi_normal 1).strictMono (phi_pos omega0_pos 0)).trans_eq (phi_fixed one_lt_omega0 _)

theorem coefficients (i : (eps.{u} 0).toType) : below E i < E ∧ below E i < H :=
  ⟨typein_lt_self i,(typein_lt_self i).trans initial_gap⟩

theorem terminal_mem : Generated eval LimitTest.g.{u} := by
  obtain ⟨i,e⟩ := typein_surj (α := (Order.succ (phi omega0 (0 : Ordinal.{u}))).toType)
    (· < ·) (show H < type (α := (Order.succ H).toType) (· < ·) by
      rw [type_toType]; exact Order.lt_succ _)
  have p : eval (.atIndex i) = LimitTest.g := by
    rw [eval,below]
    rw [e,terminal]
  rw [← p]
  exact include_generator _ _

theorem gate_off (b : Ordinal.{u}) {x : Surreal.{u}} (p : length x < E) : g b x = 0 := by
  rw [product,off (eps_limit 0) p,mul_zero]

theorem generators {T : Ordinal.{u}} (l : E ≤ T) (k : T = E ∨ H < T) (i : Code.{u}) :
    Preserves (eval i) T := by
  have h₀ : length (0 : Surreal.{u}) < T := by
    rw [length_zero]
    exact (phi_pos zero_lt_one 0).trans_le l
  have h₁ : length (1 : Surreal.{u}) < T := by
    rw [← emb_unit,length_ordinal]
    exact (one_lt_phi zero_lt_one 0).trans_le l
  intro x p
  cases i with
  | test =>
    change length (step x) < T
    unfold step
    split <;> assumption
  | predecessor =>
    change length (J E x) < T
    unfold J D
    split
    · rwa [_root_.sub_self]
    · rwa [_root_.sub_zero]
  | delay => exact (output E 0 x).trans_le l
  | literal i =>
    change length (ι (below E i)) < T
    rw [length_ordinal]
    exact (typein_lt_self i).trans_le l
  | atIndex i =>
    change length (g (below (Order.succ H) i) x) < T
    rcases k with rfl | v
    · rw [gate_off _ p]
      exact h₀
    unfold g
    split
    · rw [length_ordinal]
      exact (Order.lt_succ_iff.mp (typein_lt_self i)).trans_lt v
    exact h₀

theorem terms {I : Type u} {A : I → ℕ} {F : ∀ i, Genetic.Op.{u} (A i)}
    {n : ℕ} {f : Genetic.Op.{u} n} {γ : Ordinal.{u}} (t : Built F f)
    (a : ∀ i, TreeMap (F i) (eps γ)) : TreeMap f (eps γ) := by
  intro x hx
  have ht := eps_omega_fixed γ
  have fld : FieldBounds (eps γ) := by
    simpa only [zero_add] using Signs.Facts.fieldTrees 0 γ
  induction t with
  | coord i => exact hx i
  | zero => rw [length_zero]; exact phi_pos zero_lt_one _
  | one => rw [← emb_unit,length_ordinal]; exact one_lt_phi zero_lt_one _
  | apply i _ _ h => exact a i _ h
  | add _ _ ha hb => exact (length_add_le _ _).trans_lt (nadd_lt_omega_fixed ht ha hb)
  | sub _ _ ha hb => exact sub_closed ht ha hb
  | mul _ _ ha hb => exact fld.mul ha hb
  | div _ _ nz eq ha hb => exact fld.div ha hb (nz x) (eq x)

theorem preserves {f : Surreal.{u} → Surreal.{u}} (t : Generated eval f)
    (γ : Ordinal.{u}) (k : eps γ = E ∨ H < eps γ) :
    Preserves f (eps γ) := by
  intro x p
  exact terms t (γ := γ) (fun i y h => generators
    ((phi_normal 1).monotone (Ordinal.zero_le γ)) k i _ (h 0)) (fun _ => x) (fun _ => p)

theorem all_tests {f : Surreal.{u} → Surreal.{u}} (t : Generated eval f)
    (γ : Ordinal.{u}) (x : Surreal.{u}) (p : length x < eps γ) :
    length (f x) < phi omega0 γ := by
  rcases (Ordinal.zero_le γ).eq_or_lt with eq|h
  · subst γ
    exact (preserves t 0 (.inl rfl) x p).trans initial_gap
  have a : eps (phi omega0 γ) = phi omega0 γ := phi_fixed one_lt_omega0 _
  have b : H < eps (phi omega0 γ) := ((phi_normal _).strictMono h).trans_eq a.symm
  rw [← a]
  apply preserves t _ (.inr b)
  rw [a]
  exact p.trans_le (phi_index_mono _ one_lt_omega0.le)

theorem exact_family_rank : familyRank eval.{u} VR = ↑omega0 := by
  apply le_antisymm
  · refine iSup_le fun f => vr_le_of_bound fun γ x p => ?_
    exact ((rho_le_length _).trans_lt (all_tests f.property γ x p)).trans_le
      (phi_index_mono γ (Order.le_succ _))
  · rw [← LimitTest.exact_rank]
    exact le_iSup (fun f : {f // Generated eval f} => VR f.val) ⟨_,terminal_mem⟩

theorem limit_failure : ∃ f : Surreal.{u} → Surreal.{u},
    Generated eval f ∧ Compounds.Syntax.Generated (liftOne f) ∧ ¬ Preserves f H :=
  ⟨_,terminal_mem,generated_g H,LimitTest.failed⟩

def actual (f : Surreal.{u} → Surreal.{u}) :=
  Generated eval f ∧ Compounds.Syntax.Generated (liftOne f)

theorem sandwich (A : Set (Surreal.{u} → Surreal.{u}))
    (top : LimitTest.g ∈ A) (inside : ∀ f ∈ A, Generated eval f) :
    (⨆ f : A, VR f.val) = ↑omega0 ∧
    (∀ f ∈ A, ∀ γ x, length x < eps γ → length (f x) < phi omega0 γ) ∧
    (∃ f ∈ A, ¬ Preserves f H) := by
  refine ⟨?_,fun f a => all_tests (inside f a),_,top,LimitTest.failed⟩
  apply le_antisymm
  · rw [← exact_family_rank]
    exact iSup_le fun f => le_iSup (fun g : {g // Generated eval g} => VR g.val)
      ⟨f.val,inside f.val f.property⟩
  · rw [← LimitTest.exact_rank]
    exact le_iSup (fun f : A => VR f.val) ⟨_,top⟩

theorem actual_family :
    (⨆ f : {f // actual.{u} f}, VR f.val) = ↑omega0 ∧
    (∀ f, actual.{u} f → ∀ γ x, length x < eps γ → length (f x) < phi omega0 γ) ∧
    (∃ f, actual.{u} f ∧ ¬ Preserves f H) :=
  sandwich {f | actual f} ⟨terminal_mem,generated_g H⟩ (fun _ p => p.1)

end Dissertation.Phase2.Witness.Delay
