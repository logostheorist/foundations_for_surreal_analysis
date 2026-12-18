import SurrealAnalysis.Compounds.P2CompoundGrid

/-! Addendum 14. Ground atomic diagrams. The new point model preserves
all closed atomic and negated atomic formulas, allowing arbitrary extra
functions and relations. No ambient theory is imposed on this model. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Compounds.Grid
open Dissertation.SurdReview Dissertation.B060 Ordinal

structure Language where
  func : ℕ → Type v
  rel : ℕ → Type v

variable {k : ℕ} {L : Language.{v}} {A B : Type w}

inductive Term (A : Type w) (L : Language.{v}) (k : ℕ)
  | name (a : A)
  | zero
  | one
  | add (t s : Term A L k)
  | table (args : Fin k → Term A L k)
  | app {n : ℕ} (f : L.func n) (args : Fin n → Term A L k)

inductive Atom (A : Type w) (L : Language.{v}) (k : ℕ)
  | eq (s t : Term A L k)
  | rel {n : ℕ} (r : L.rel n) (args : Fin n → Term A L k)

structure Model (A B : Type w) (L : Language.{v}) (k : ℕ) where
  name : A → B
  zero : B
  one : B
  add : B → B → B
  table : (Fin k → B) → B
  funs : ∀ {n}, L.func n → (Fin n → B) → B
  rels : ∀ {n}, L.rel n → (Fin n → B) → Prop

def eval (M : Model A B L k) : Term A L k → B
  | .name a => M.name a
  | .zero => M.zero
  | .one => M.one
  | .add t s => M.add (eval M t) (eval M s)
  | .table a => M.table (fun i => eval M (a i))
  | .app f a => M.funs f (fun i => eval M (a i))

def holds (M : Model A B L k) : Atom A L k → Prop
  | .eq s t => eval M s = eval M t
  | .rel r a => M.rels r (fun i => eval M (a i))

def Diagram (M : Model A A L k) (N : Model A B L k) :=
  ∀ a, holds N a ↔ holds M a

def enlarge (M : Model A A L k) : Model A (Option A) L k where
  name a := some (M.name a)
  zero := some M.zero
  one := some M.one
  add x y := some (M.add (x.getD M.zero) (y.getD M.zero))
  table a := some (M.table fun i => (a i).getD M.zero)
  funs f a := some (M.funs f fun i => (a i).getD M.zero)
  rels r a := M.rels r fun i => (a i).getD M.zero

theorem old_value (M : Model A A L k) (t : Term A L k) :
    eval (enlarge M) t = some (eval M t) := by
  induction t <;> simp_all only [eval,enlarge,Option.getD_some]

theorem unnamed (M : Model A A L k) :
    Diagram M (enlarge M) ∧ ∃ b, ∀ a, (enlarge M).name a ≠ b := by
  refine ⟨?_,none, fun _ => nofun⟩
  intro a
  cases a <;> simp only [holds,old_value] <;> simp [enlarge]

abbrev Tree (γ : Ordinal.{u}) := {x : Surreal.{u} // length x < eps γ}

def natPoint (γ : Ordinal.{u}) (n : ℕ) : Tree γ := by
  refine ⟨n,?_⟩
  rw [← nat_embedding,length_ordinal]
  apply (nat_lt_omega0 _).trans
  have h : 1 < eps γ := one_lt_phi zero_lt_one γ
  simpa only [opow_one,eps_omega_fixed] using (isNormal_opow one_lt_omega0).strictMono h

variable {γ : Ordinal.{u}}

def plus (a b : Tree γ) : Tree γ :=
  ⟨a.val + b.val,(length_add_le _ _).trans_lt
    (nadd_lt_omega_fixed (eps_omega_fixed γ) a.property b.property)⟩

def restricted (p : Lattice k → ℕ) (x : Fin k → Tree γ) : Tree γ :=
  ⟨extension p (fun i => (x i).val),epsilon_output _ _ _⟩

def named (γ : Ordinal.{u}) (p : Lattice k → ℕ)
    (f : ∀ {n}, L.func n → (Fin n → Tree γ) → Tree γ)
    (r : ∀ {n}, L.rel n → (Fin n → Tree γ) → Prop) : Model (Tree γ) (Tree γ) L k :=
  ⟨id,natPoint γ 0,natPoint γ 1,plus,restricted p,f,r⟩

def numeral : ℕ → Term A L k
  | 0 => .zero
  | n+1 => .add (numeral n) .one

variable (p : Lattice k → ℕ)
  (f : ∀ {n}, L.func n → (Fin n → Tree γ) → Tree γ)
  (r : ∀ {n}, L.rel n → (Fin n → Tree γ) → Prop)

theorem numeral_value (n : ℕ) :
    eval (named (L := L) γ p f r) (numeral n) = natPoint γ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral,eval,ih]
    apply Subtype.ext
    exact (congrArg (fun x : Surreal.{u} => (n : Surreal.{u}) + x) Nat.cast_one).trans
      (Nat.cast_succ n).symm

theorem grid_atom (n : Lattice k) :
    holds (named (L := L) γ p f r) (.eq (.table fun i => numeral (n i)) (numeral (p n))) := by
  simp only [holds,eval,numeral_value]
  exact Subtype.ext (on_grid p n)

theorem named_atom (x : Fin k → Tree γ) (y : Tree γ) :
    holds (named (L := L) γ p f r) (.eq (.table fun i => .name (x i)) (.name y)) ↔
      extension p (fun i => (x i).val) = y.val :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem off_grid_atom (x : Fin k → Tree γ) (y : Tree γ)
    (h : ¬ ∃ n, point n = fun i => (x i).val) :
    holds (named (L := L) γ p f r) (.eq (.table fun i => .name (x i)) (.name y)) ↔
      y.val = 0 := by
  rw [named_atom,off_grid _ _ h,eq_comm]

end Dissertation.Phase2.Compounds.Grid
