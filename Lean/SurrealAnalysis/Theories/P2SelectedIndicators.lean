import SurrealAnalysis.Preimages.P2Selected

/-! Lemma 16 in any ordered field expansion whose only primitive
relation is strict order. Assignments can include named parameters. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Selection
open FirstOrder FirstOrder.Language
open scoped Classical
variable {K : Type u} [LinearOrderedField K] {L : Language.{v,w}} [L.Structure K]
  {H : Set (K → K)} {α : Type*}

structure Arithmetic (H : Set (K → K)) : Prop where
  zero : (fun _ => 0) ∈ H
  one : (fun _ => 1) ∈ H
  sub : ∀ {f g}, f ∈ H → g ∈ H → (fun x => f x - g x) ∈ H
  mul : ∀ {f g}, f ∈ H → g ∈ H → (fun x => f x * g x) ∈ H
  step : ∀ {f}, f ∈ H → (fun x => if f x < 0 then 0 else 1) ∈ H

def chi (K : Type u) [LinearOrderedField K] (P : K → Prop) : K → K :=
  fun x => if P x then 1 else 0

variable (h : Arithmetic H)
include h

theorem equal_test {f g : K → K} (a : f ∈ H) (b : g ∈ H) :
    chi K (fun x => f x = g x) ∈ H := by
  convert h.step (h.sub h.zero (h.mul (h.sub a b) (h.sub a b))) using 1
  funext x
  by_cases e : f x = g x
  · simp [chi,e]
  · simp [chi,e,mul_self_pos.mpr (sub_ne_zero.mpr e)]

theorem less_test {f g : K → K} (a : f ∈ H) (b : g ∈ H) :
    chi K (fun x => f x < g x) ∈ H := by
  convert h.sub h.one (h.step (h.sub a b)) using 1
  funext x
  by_cases e : f x < g x <;> simp [chi,sub_neg,e]

theorem implies_test {P Q : K → Prop} (a : chi K P ∈ H) (b : chi K Q ∈ H) :
    chi K (fun x => P x → Q x) ∈ H := by
  convert h.sub h.one (h.mul a (h.sub h.one b)) using 1
  funext x
  by_cases p : P x <;> by_cases q : Q x <;> simp [chi,p,q]

theorem indicator (order : ∀ {k} (R : L.Relations k), ∃ i j : Fin k,
    ∀ z : Fin k → K, Structure.RelMap R z ↔ z i < z j)
    (ops : ∀ {k} (g : L.Functions k) (z : Fin k → K → K), (∀ i, z i ∈ H) →
      (fun x => Structure.funMap g (fun i => z i x)) ∈ H)
    (a : α → K → K) (ha : ∀ i, a i ∈ H)
    {φ : L.Formula α} (q : φ.IsQF) :
    chi K (fun x => φ.Realize (fun i => a i x)) ∈ H := by
  have term (t : L.Term (α ⊕ Fin 0)) :
      (fun x => t.realize (Sum.elim (fun i => a i x) default)) ∈ H := by
    induction t with
    | var i => cases i with
      | inl i => exact ha i
      | inr i => exact Fin.elim0 i
    | func g z ih => exact ops g _ ih
  induction q with
  | falsum =>
    convert h.zero using 1
    funext x
    simp [chi,Formula.Realize,BoundedFormula.Realize]
  | of_isAtomic u =>
    cases u with
    | equal t s => exact equal_test h (term t) (term s)
    | rel R ts =>
      obtain ⟨i,j,l⟩ := order R
      simp only [Formula.Realize,BoundedFormula.realize_rel,l]
      exact less_test h (term (ts i)) (term (ts j))
  | imp _ _ ih ik => exact implies_test h ih ik

end Dissertation.Phase2.Witness.Selection
