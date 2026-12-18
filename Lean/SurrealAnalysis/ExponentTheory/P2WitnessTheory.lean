import SurrealAnalysis.ExponentTheory.P2WitnessOmega

/-! §7.3. Actual formulas of the proposed language. No exponent
function symbol or external constants are added. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language
inductive FunctionSymbol : ℕ → Type where
  | zero : FunctionSymbol 0
  | one : FunctionSymbol 0
  | neg : FunctionSymbol 1
  | plus : FunctionSymbol 2
  | times : FunctionSymbol 2
  | exp : FunctionSymbol 1
  | omega : FunctionSymbol 1

inductive RelationSymbol : ℕ → Type where
  | lt : RelationSymbol 2

def L : Language.{0,0} := ⟨FunctionSymbol,RelationSymbol⟩
abbrev T (α : Type*) := L.Term α
variable {α : Type*}

def zero : T α := .func FunctionSymbol.zero (fun i => Fin.elim0 i)
def one : T α := .func FunctionSymbol.one (fun i => Fin.elim0 i)
def plus (x y : T α) : T α := .func FunctionSymbol.plus ![x,y]
def times (x y : T α) : T α := .func FunctionSymbol.times ![x,y]
def neg (x : T α) : T α := .func FunctionSymbol.neg (fun _ => x)
def exp (x : T α) : T α := .func FunctionSymbol.exp (fun _ => x)
def om (x : T α) : T α := .func FunctionSymbol.omega (fun _ => x)
def lt (x y : T α) : L.Formula α :=
  Relations.formula (L := L) RelationSymbol.lt ![x,y]
def eq (x y : T α) := x.equal y

theorem lt_qf (x y : T α) : (lt x y).IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF
theorem eq_qf (x y : T α) : (eq x y).IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF

class Ops (K : Type u) where
  E : K → K
  W : K → K

section Field
variable {K : Type u} [LinearOrderedField K] [Ops K]

def evaluate : ∀ {n}, FunctionSymbol n → (Fin n → K) → K
  | _,.zero,_ => 0
  | _,.one,_ => 1
  | _,.neg,x => -x 0
  | _,.plus,x => x 0 + x 1
  | _,.times,x => x 0 * x 1
  | _,.exp,x => Ops.E (x 0)
  | _,.omega,x => Ops.W (x 0)

def relate : ∀ {n}, RelationSymbol n → (Fin n → K) → Prop
  | _,.lt,x => x 0 < x 1

instance expansion : L.Structure K where
  funMap := evaluate
  RelMap := relate

variable (p : α → K) (x y : T α)

@[simp] theorem run_zero : Term.realize p zero = 0 := rfl
@[simp] theorem run_one : Term.realize p one = 1 := rfl
@[simp] theorem run_plus : Term.realize p (plus x y) = x.realize p + y.realize p := rfl
@[simp] theorem run_times : Term.realize p (times x y) = x.realize p * y.realize p := rfl
@[simp] theorem run_neg : Term.realize p (neg x) = -x.realize p := rfl
@[simp] theorem run_exp : Term.realize p (exp x) = Ops.E (x.realize p) := rfl
@[simp] theorem run_om : Term.realize p (om x) = Ops.W (x.realize p) := rfl
@[simp] theorem run_lt : (lt x y).Realize p ↔ x.realize p < y.realize p := by
  rw [lt,Formula.realize_rel]
  rfl
@[simp] theorem run_eq : (eq x y).Realize p ↔ x.realize p = y.realize p :=
  Formula.realize_equal

end Field

def numer : ℕ → T α
  | 0 => zero
  | n+1 => plus (numer n) one

def power (x : T α) : ℕ → T α
  | 0 => one
  | n+1 => times (power x n) x

@[simp] theorem run_numer {K : Type u} [LinearOrderedField K] [Ops K] (p : α → K) (n : ℕ) :
    Term.realize p (numer n) = (n : K) := by
  induction n <;> simp_all [numer]

@[simp] theorem run_power {K : Type u} [LinearOrderedField K] [Ops K]
    (p : α → K) (x : T α) (n : ℕ) : Term.realize p (power x n) = x.realize p ^ n := by
  induction n <;> simp_all [power,pow_succ]

def comparisons (x y t : T α) : L.Formula α :=
  ((lt t y).imp ((lt (om t) x) ⊔ (lt (om t) (neg x)))) ⊓
  ((lt y t).imp ((lt x (om t)) ⊓ (lt (neg x) (om t))))

theorem comparison_qf (x y t : T α) : (comparisons x y t).IsQF :=
  ((lt_qf _ _).imp ((lt_qf _ _).sup (lt_qf _ _))).inf
    ((lt_qf _ _).imp ((lt_qf _ _).inf (lt_qf _ _)))

def ψ (x y : T α) : L.Formula α :=
  (eq x zero).not ⊓
    (comparisons (x.relabel Sum.inl) (y.relabel Sum.inl)
      (.var (.inr (0 : Fin 1)))).iAlls id

def totality : Matrix L :=
  let x : T (Fin 1 ⊕ Fin 1) := .var (.inl 0)
  let y : T (Fin 1 ⊕ Fin 1) := .var (.inr 0)
  ⟨1,1,(eq x zero).not.imp (ψ x y)⟩

def tau : L.Sentence := sentence totality

def Leading {K : Type u} [LinearOrderedField K] (w : K → K) (x y : K) :=
  x ≠ 0 ∧ ∀ t, (t < y → w t < |x|) ∧ (y < t → |x| < w t)

section Field
variable {K : Type u} [LinearOrderedField K] [Ops K]

theorem comparisons_iff (p : α → K) (x y t : T α) :
    (comparisons x y t).Realize p ↔
      (t.realize p < y.realize p → Ops.W (t.realize p) < |x.realize p|) ∧
      (y.realize p < t.realize p → |x.realize p| < Ops.W (t.realize p)) := by
  simp only [comparisons,Formula.realize_inf,Formula.realize_imp,Formula.realize_sup,
    run_lt,run_om,run_neg,abs_eq_max_neg,lt_max_iff,max_lt_iff]

theorem psi_iff (p : α → K) (x y : T α) :
    (ψ x y).Realize p ↔ Leading Ops.W (x.realize p) (y.realize p) := by
  rw [ψ,Formula.realize_inf,Formula.realize_not,run_eq,run_zero,Formula.realize_iAlls]
  simp only [comparisons_iff,Term.realize_var,Term.realize_relabel,id_eq,Sum.elim_inr,
    Function.comp_def,Sum.elim_inl,Leading]
  exact and_congr_right fun _ => ⟨fun h t => h (fun _ => t),fun h t => h (t 0)⟩

theorem tau_iff : K ⊨ tau ↔ ∀ x : K, ∃ y, x ≠ 0 → Leading Ops.W x y := by
  rw [tau,sentence_iff]
  unfold Sat totality
  simp only [Formula.realize_imp,Formula.realize_not,run_eq,run_zero,psi_iff,
    Term.realize_var,Sum.elim_inl,Sum.elim_inr]
  constructor
  · intro h x
    obtain ⟨y,p⟩ := h (fun _ => x)
    exact ⟨_,p⟩
  · intro h x
    obtain ⟨y,p⟩ := h (x 0)
    exact ⟨fun _ => y,p⟩

omit [Ops K] in
theorem leading_unique {w : K → K} {x y z : K} (p : Leading w x y) (q : Leading w x z) :
    y = z := by
  have u {a b : K} (h : Leading w x a) (k : Leading w x b) (l : a < b) : False := by
    obtain ⟨t,m,n⟩ := exists_between l
    exact lt_asymm ((h.2 t).2 m) ((k.2 t).1 n)
  exact le_antisymm (le_of_not_gt (u q p)) (le_of_not_gt (u p q))

end Field
end Dissertation.Phase2.Witness.Omega
