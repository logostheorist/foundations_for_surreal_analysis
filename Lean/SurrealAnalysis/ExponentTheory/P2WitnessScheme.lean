import SurrealAnalysis.ExponentTheory.P2WitnessChain

/-! The proposed seventeen axioms, as a set of sentences in the
original language. The first item uses the ordered-field laws,
positive square roots and monic odd-degree polynomial roots.
For item (16) use the equivalent empty-block closure of each
ground literal, so all sentences have the same AE construction.
Items (10) and (13) are retained separately. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness.Omega
open FirstOrder FirstOrder.Language

abbrev Block (m n : ℕ) := L.Formula (Fin m ⊕ Fin n)
abbrev Input (m n : ℕ) := T (Fin m ⊕ Fin n)

def x {m n : ℕ} (i : Fin m) : Input m n := .var (.inl i)
def y {m n : ℕ} (i : Fin n) : Input m n := .var (.inr i)

def monic (n : ℕ) : Input n 1 :=
  (List.finRange n).foldl (fun t i => plus t (times (x i) (power (y 0) i.val)))
    (power (y 0) n)

def laws : Block 3 0 :=
  let a : Input 3 0 := x 0
  let b : Input 3 0 := x 1
  let c : Input 3 0 := x 2
  eq (plus (plus a b) c) (plus a (plus b c)) ⊓ eq (plus a b) (plus b a) ⊓
  eq (plus a zero) a ⊓ eq (plus a (neg a)) zero ⊓
  eq (times (times a b) c) (times a (times b c)) ⊓ eq (times a b) (times b a) ⊓
  eq (times a one) a ⊓ eq (times a (plus b c)) (plus (times a b) (times a c)) ⊓
  lt zero one ⊓ (lt a a).not ⊓ ((lt a b ⊓ lt b c).imp (lt a c)) ⊓
  (lt a b ⊔ eq a b ⊔ lt b a) ⊓
  ((lt a b).imp (lt (plus a c) (plus b c))) ⊓
  ((lt zero a ⊓ lt zero b).imp (lt zero (times a b)))

inductive FieldIndex where
  | ordered
  | inverse
  | square
  | odd (n : ℕ)

def rcf : FieldIndex → Matrix L
  | .ordered => ⟨3,0,laws⟩
  | .inverse => ⟨1,1,(eq (x 0) zero).not.imp (eq (times (x 0) (y 0)) one)⟩
  | .square => ⟨1,1,(lt zero (x 0)).imp (eq (times (y 0) (y 0)) (x 0))⟩
  | .odd n => ⟨2*n+1,1,eq (monic (2*n+1)) zero⟩

def shifted (z : Input 1 2) : Block 1 2 := eq z (om z)
def fixedNeighbours : Matrix L := ⟨1,2,(shifted (x 0)).imp
  ((lt (y 0) (x 0) ⊓ lt (x 0) (y 1)) ⊓ (shifted (y 0) ⊓ shifted (y 1)))⟩

def StepGuard {α : Type*} (a b : T α) : L.Formula α :=
  (lt (neg one) b ⊓ lt b zero) ⊓ (lt (om b) a ⊓ lt a one)
def Fix {α : Type*} (a : T α) : L.Formula α := eq (exp (om a)) (om (om a))

def GroundLiteral (σ : L.Sentence) := σ.IsAtomic ∨ ∃ a : L.Sentence, a.IsAtomic ∧ σ = a.not

def ground (σ : L.Sentence) : Matrix L := ⟨0,0,σ.relabel Empty.elim⟩

inductive Index (table : L.Theory) (caps : Set (T Empty)) where
  | field (i : FieldIndex)
  | expLaw
  | onto
  | zero
  | growth (n : ℕ)
  | omegaLaw
  | fixed
  | infinite (n : ℕ)
  | separation (n : ℕ)
  | neighbours
  | shrink
  | approximate
  | neighboursAgain
  | bridge
  | guarded
  | recorded (σ : L.Sentence) (h : GroundLiteral σ) (t : σ ∈ table)
  | capped (a : T Empty) (h : a ∈ caps)

variable {table : L.Theory} {caps : Set (T Empty)}

def block : Index table caps → Matrix L
  | .field i => rcf i
  | .expLaw => ⟨2,0,eq (exp (plus (x 0) (x 1))) (times (exp (x 0)) (exp (x 1))) ⊓
      lt zero (exp (x 0)) ⊓ lt (x 0) (exp (x 0)) ⊓
      ((lt (x 0) (x 1)).imp (lt (exp (x 0)) (exp (x 1))))⟩
  | .onto => ⟨1,1,(lt zero (x 0)).imp (eq (exp (y 0)) (x 0))⟩
  | .zero => ⟨0,0,eq (exp zero) one ⊓ eq (om zero) one⟩
  | .growth k => -- Revision 191 indexes the positive exponents by k + 1.
    let n := k + 1
    ⟨1,0,(lt (numer (n*n)) (x 0)).imp (lt (power (x 0) n) (exp (x 0)))⟩
  | .omegaLaw => ⟨2,0,eq (om (plus (x 0) (x 1))) (times (om (x 0)) (om (x 1))) ⊓
      ((lt (x 0) (x 1)).imp (lt (om (x 0)) (om (x 1))))⟩
  | .fixed => ⟨0,1,eq (om (y 0)) (y 0)⟩
  | .infinite n => ⟨1,0,(lt zero (x 0)).imp (lt (numer n) (om (x 0)))⟩
  | .separation n => ⟨2,0,(lt (x 0) (x 1)).imp
      (lt (times (om (x 0)) (numer n)) (om (x 1)))⟩
  | .neighbours => fixedNeighbours
  | .shrink => ⟨1,1,(lt zero (x 0)).imp (lt (times (x 0) (om (y 0))) (om one))⟩
  | .approximate => ⟨2,1,(lt zero (x 0) ⊓ lt zero (x 1)).imp (C (x 0) (y 0) (x 1))⟩
  | .neighboursAgain => fixedNeighbours
  | .bridge => ⟨1,1,(lt zero (x 0)).imp (eq (exp (om (x 0))) (om (om (y 0))))⟩
  | .guarded => ⟨2,0,(StepGuard (x 0) (x 1)).imp (Fix (x 0))⟩
  | .recorded σ _ _ => ground σ
  | .capped a _ => ⟨1,0,((lt (x 0) one).not ⊓ (lt (a.relabel Empty.elim) (x 0)).not).imp
      (Fix (x 0))⟩

def T₀ (table : L.Theory) (caps : Set (T Empty)) : L.Theory :=
  Set.range (fun i : Index table caps => sentence (block i))

theorem ground_qf {σ : L.Sentence} (h : GroundLiteral σ) : (ground σ).formula.IsQF := by
  rcases h with a|⟨q,a,rfl⟩
  · exact a.isQF.relabel _
  exact a.isQF.not.relabel _

theorem ground_iff {σ : L.Sentence} {M : Type*} [L.Structure M] :
    M ⊨ sentence (ground σ) ↔ M ⊨ σ := by
  rw [sentence_iff]
  unfold Sat ground
  dsimp only
  simp only [Formula.realize_relabel,Unique.eq_default
    (α := Empty → M)]
  simp [Sentence.Realize]

theorem field_qf (i : FieldIndex) : (rcf i).formula.IsQF := by
  cases i <;> simp only [rcf,laws]
  all_goals
    repeat first | apply lt_qf | apply eq_qf | apply BoundedFormula.IsQF.imp
                 | apply BoundedFormula.IsQF.inf | apply BoundedFormula.IsQF.sup
                 | apply BoundedFormula.IsQF.not | apply BoundedFormula.IsQF.falsum

theorem block_qf (i : Index table caps) : (block i).formula.IsQF := by
  cases i
  case field i => exact field_qf i
  case recorded σ h _ => exact ground_qf h
  all_goals
    simp only [block,fixedNeighbours,shifted,StepGuard,Fix,C]
    repeat first | apply lt_qf | apply eq_qf | apply BoundedFormula.IsQF.imp
                 | apply BoundedFormula.IsQF.inf | apply BoundedFormula.IsQF.sup
                 | apply BoundedFormula.IsQF.not | apply BoundedFormula.IsQF.falsum

theorem theory_ae : ∀ σ ∈ T₀ table caps, IsAE σ := by
  rintro _ ⟨i,rfl⟩
  exact ⟨_,block_qf i,rfl⟩

end Dissertation.Phase2.Witness.Omega
