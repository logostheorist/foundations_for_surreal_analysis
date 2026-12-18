import SurrealAnalysis.ExponentTheory.P2WitnessScheme
import SurrealAnalysis.Preimages.P2Selected
import SurrealAnalysis.Theories.P2SelectedTerms

/-! Selected theory after expansion of abbreviations. Reuse just the
ordered field part of the exponent-language syntax. No clause here
mentions its two extra unary symbols. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Selection
open FirstOrder FirstOrder.Language
variable {L : Language.{u,v}} (j : Omega.L →ᴸ L) {n : ℕ}

theorem translated {α : Type*} {φ : Omega.L.Formula α} (q : φ.IsQF) :
    (j.onBoundedFormula φ).IsQF := by
  induction q with
  | falsum => exact .falsum
  | of_isAtomic a =>
    cases a with
    | equal => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ a b => exact a.imp b

def fieldBlock (i : Omega.FieldIndex) : Matrix L :=
  ⟨_,_,j.onBoundedFormula (Omega.rcf i).formula⟩

abbrev Input (L : Language.{u,v}) (n : ℕ) := L.Term (Fin n ⊕ Fin 0)
abbrev Block (L : Language.{u,v}) (n : ℕ) := L.Formula (Fin n ⊕ Fin 0)

def lt (x y : Input L n) : Block L n :=
  (j.onRelation Omega.RelationSymbol.lt).formula ![x,y]

def product (x y : Input L n) : Input L n :=
  .func (j.onFunction Omega.FunctionSymbol.times) ![x,y]

def sum (x y : Input L n) : Input L n :=
  .func (j.onFunction Omega.FunctionSymbol.plus) ![x,y]

inductive Guard (L : Language.{u,v}) (n : ℕ)
  | less (x y : Input L n)
  | quotient (a b z : Input L n)
  | positive (a : Input L n)
  | equal (x y : Input L n)

def guard : Guard L n → Block L n
  | .less x y => lt j x y
  | .quotient a b z => (b.equal (j.onTerm Omega.zero)).not ⊓ (product j b z).equal a
  | .positive a => lt j (j.onTerm Omega.zero) a
  | .equal x y => x.equal y

theorem guard_qf (g : Guard L n) : (guard j g).IsQF := by
  cases g <;> simp only [guard,lt]
  all_goals
    repeat first | exact (BoundedFormula.IsAtomic.equal _ _).isQF
                 | exact (BoundedFormula.IsAtomic.rel _ _).isQF
                 | apply BoundedFormula.IsQF.inf | apply BoundedFormula.IsQF.not

def guarded (p : Block L n) : List (Guard L n) → Block L n
  | [] => p
  | g :: gs => (guard j g).imp (guarded p gs)

theorem guarded_qf {p : Block L n} (h : p.IsQF) (gs : List (Guard L n)) :
    (guarded j p gs).IsQF := by
  induction gs with
  | nil => exact h
  | cons g _ a => exact (guard_qf j g).imp a

theorem guarded_iff {M : Type*} [L.Structure M] (p : Block L n) (gs : List (Guard L n))
    (x : Fin n ⊕ Fin 0 → M) :
    (guarded j p gs).Realize x ↔ (∀ g ∈ gs, (guard j g).Realize x) → p.Realize x := by
  induction gs with
  | nil => simp [guarded]
  | cons g gs a =>
    rw [guarded,Formula.realize_imp,a,List.forall_mem_cons]
    exact ⟨fun h k => h k.1 k.2,fun h b c => h ⟨b,c⟩⟩

structure Law (L : Language.{u,v}) where
  arity : ℕ
  conditions : List (Guard L arity)
  conclusion : Guard L arity

def universalBlock (r : Law L) : Matrix L :=
  ⟨r.arity,0,guarded j (guard j r.conclusion) r.conditions⟩

inductive TableIndex (Q : Type*) [LT Q] where
  | zero
  | one
  | add (a b : Q)
  | mul (a b : Q)
  | compare (a b : Q) (h : a < b)

variable {Q : Type*} [LinearOrderedField Q] (c : Q → Input L 0)

def tableAtom : TableIndex Q → Guard L 0
  | .zero => .equal (c 0) (j.onTerm Omega.zero)
  | .one => .equal (c 1) (j.onTerm Omega.one)
  | .add a b => .equal (c (a+b)) (sum j (c a) (c b))
  | .mul a b => .equal (c (a*b)) (product j (c a) (c b))
  | .compare a b _ => .less (c a) (c b)

def table (i : TableIndex Q) : Law L := ⟨0,[],tableAtom j c i⟩

def compile (options structural : Set (Law L)) (chosen : Set (Designated L)) : Scheme L where
  field := Set.range (sentence ∘ fieldBlock j)
  ae := by
    rintro _ ⟨i,rfl⟩
    exact ⟨fieldBlock j i,translated j (Omega.field_qf i),rfl⟩
  universal := universalBlock j '' (options ∪ Set.range (table j c) ∪ structural)
  guards := by
    rintro _ ⟨r,_,rfl⟩
    exact ⟨guarded_qf j (guard_qf j _) _,rfl⟩
  S := chosen

variable {K : Type*} [LinearOrderedField K] [L.Structure K]

structure FieldSymbols (j : Omega.L →ᴸ L) (K : Type*) [LinearOrderedField K]
    [L.Structure K] : Prop where
  zero : ∀ {m} (v : Fin m ⊕ Fin 0 → K), (j.onTerm Omega.zero).realize v = 0
  one : ∀ {m} (v : Fin m ⊕ Fin 0 → K), (j.onTerm Omega.one).realize v = 1
  add : ∀ {m} (v : Fin m ⊕ Fin 0 → K) (a b : Input L m),
    (sum j a b).realize v = a.realize v + b.realize v
  mul : ∀ {m} (v : Fin m ⊕ Fin 0 → K) (a b : Input L m),
    (product j a b).realize v = a.realize v * b.realize v
  order : ∀ {m} (v : Fin m ⊕ Fin 0 → K) (a b : Input L m),
    (lt j a b).Realize v ↔ a.realize v < b.realize v

theorem quotient_iff (p : FieldSymbols j K) (a b z : Input L n) (v : Fin n ⊕ Fin 0 → K) :
    (guard j (.quotient a b z)).Realize v ↔
      b.realize v ≠ 0 ∧ z.realize v = a.realize v / b.realize v := by
  rw [guard,Formula.realize_inf,Formula.realize_not,Formula.realize_equal,
    Formula.realize_equal,p.zero,p.mul]
  exact and_congr_right fun h => by rw [eq_div_iff h,mul_comm]

theorem read_table (p : FieldSymbols j K) (v : Fin 0 ⊕ Fin 0 → K)
    (opt laws : Set (Law L)) (S : Set (Designated L))
    (model : K ⊨ axioms (compile j c opt laws S)) :
    Tables (fun q => (c q).realize v) := by
  have h (i : TableIndex Q) :
      (guard j (tableAtom j c i)).Realize v := by
    have t := ((model_iff _).mp model).2.1 (universalBlock j (table j c i))
      ⟨_,.inl (.inr (Set.mem_range_self i)),rfl⟩
    obtain ⟨y,r⟩ := (sentence_iff _).mp t (fun _ => 0)
    simp only [Sat,universalBlock,table,guarded] at r
    convert r using 1
    exact Subsingleton.elim _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [tableAtom,guard,Formula.realize_equal,p.zero] using h .zero
  · simpa only [tableAtom,guard,Formula.realize_equal,p.one] using h .one
  · exact fun a b => by simpa only [tableAtom,guard,Formula.realize_equal,p.add] using h (.add a b)
  · exact fun a b => by simpa only [tableAtom,guard,Formula.realize_equal,p.mul] using h (.mul a b)
  · exact fun a b l => (p.order v _ _).mp (h (.compare a b l))

end Dissertation.Phase2.Witness.Selection
