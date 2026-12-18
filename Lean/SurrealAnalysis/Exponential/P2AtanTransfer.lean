import SurrealAnalysis.Exponential.P2AtanIndices
import SurrealAnalysis.Exponential.P2IntervalRecursion

/-! Only universal ordered-field transfer in three variables is required.
Division is totalized and the conditional is an abbreviation for a pair
of guarded cases. No analytic function or quantified index is transferred. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Atan
open scoped Dissertation.Phase2.Cuesta

inductive Expr where
  | x | y | z
  | lit (n : ℕ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | div (a b : Expr)
  | pow (a : Expr) (n : ℕ)
  | branch (a b c d : Expr)

variable {K : Type*} [LinearOrderedField K]
def Expr.run (x y z : K) : Expr → K
  | .x => x
  | .y => y
  | .z => z
  | .lit n => n
  | .add a b => run x y z a + run x y z b
  | .sub a b => run x y z a - run x y z b
  | .mul a b => run x y z a * run x y z b
  | .div a b => run x y z a / run x y z b
  | .pow a n => run x y z a ^ n
  | .branch a b c d => if run x y z a < run x y z b then run x y z c else run x y z d

def approx (a : Expr) : ℕ → Expr
  | 0 => .lit 0
  | n+1 => .add (approx a n) (.mul (.pow (.sub (.lit 0) (.lit 1)) n)
    (.div (.pow a (2*n+1)) (.lit (2*n+1))))

def delta (a b : Expr) := Expr.div (.sub b a) (.add (.lit 1) (.mul a b))
def code (a b : Expr) (n : ℕ) := Expr.branch a b (approx (delta a b) (2*(n+1)))
  (.sub (.lit 0) (approx (delta b a) (2*(n+1)+1)))

theorem approx_run (a : Expr) (n : ℕ) (x y z : K) :
    (approx a n).run x y z = poly (a.run x y z) n := by
  induction n with
  | zero => simp [approx,Expr.run,poly]
  | succ n ih => simp [approx,Expr.run,poly,ih]

theorem code_run (a b : Expr) (n : ℕ) (x y z : K) :
    (code a b n).run x y z = step (a.run x y z) (b.run x y z) n := by
  simp only [code,step,Expr.run,↓approx_run,delta,gap,Nat.cast_zero,Nat.cast_one,zero_sub]

/-- The external real closed field input, restricted to strict order
types of triples in the unit interval and comparisons of field terms. -/
def Test (K : Type*) [LinearOrderedField K] (a b : Expr) (strict middle : Bool) :=
  ∀ x y z : K, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 →
    x ≠ y → y ≠ z → x ≠ z → (middle = true → (x < y ∧ y < z ∨ z < y ∧ y < x)) →
    if strict then a.run x y z < b.run x y z else a.run x y z ≤ b.run x y z

def Transfer := ∀ a b s m, Test ℝ a b s m → Test Surreal.{u} a b s m

theorem laws (tr : Transfer.{u}) :
    IntervalRule.Laws (Set.Icc (0 : Surreal.{u}) 1) step := by
  constructor
  · rintro x y z a c (⟨l,r⟩|⟨l,r⟩)
    · exact ⟨a.1.trans l.le,r.le.trans c.2⟩
    exact ⟨c.1.trans l.le,r.le.trans a.2⟩
  · intro x y a b ne n m
    have r : Test ℝ (.add (code .x .y n) (code .y .x m)) (.lit 0) true false := by
      intro x y z u v _ k _ _ _
      simp only [if_true,↓code_run,Expr.run,Nat.cast_zero]
      have l := loss_pos u v k n
      have q := loss_pos v u k.symm m
      unfold loss at l q
      linarith only [l,q]
    obtain ⟨z,c,d,e⟩ : ∃ z ∈ Set.Icc (0 : Surreal.{u}) 1, y ≠ z ∧ x ≠ z := by
      rcases lt_or_gt_of_ne ne with h|h
      · obtain ⟨z,l,t⟩ := exists_between h
        exact ⟨_,⟨a.1.trans l.le,t.le.trans b.2⟩,t.ne',l.ne⟩
      obtain ⟨z,l,t⟩ := exists_between h
      exact ⟨_,⟨b.1.trans l.le,t.le.trans a.2⟩,l.ne,t.ne'⟩
    simpa only [if_true,↓code_run,Expr.run,Nat.cast_zero] using
      tr _ _ _ _ r x y z a b c ne d e (by simp)
  · intro x y z a b c mid n
    obtain ⟨m,h⟩ := split n
    have r : Test ℝ (code .x .z n) (.add (code .x .y m) (code .y .z m)) false true := by
      intro x y z u v w _ _ _ k
      simpa only [↓code_run,Expr.run,Bool.false_eq_true,if_false] using h u v w (k rfl)
    have ne : x ≠ y ∧ y ≠ z ∧ x ≠ z := mid.elim
      (fun l => ⟨l.1.ne,l.2.ne,(l.1.trans l.2).ne⟩)
      (fun l => ⟨l.2.ne',l.1.ne',(l.1.trans l.2).ne'⟩)
    refine ⟨m,m,?_⟩
    simpa only [↓code_run,Expr.run,Bool.false_eq_true,if_false] using tr _ _ _ _ r x y z a b c ne.1 ne.2.1 ne.2.2 (fun _ => mid)
  intro x y z a b c d e f n m
  obtain ⟨k,h⟩ := merge n m
  have r : Test ℝ (.add (code .x .y n) (code .y .z m)) (code .x .z k) false false := by
    intro x y z u v w i j l _
    simpa only [↓code_run,Expr.run,Bool.false_eq_true,if_false] using h u v w i j l
  refine ⟨k,?_⟩
  simpa only [↓code_run,Expr.run,Bool.false_eq_true,if_false] using tr _ _ _ _ r x y z a b c d e f (by simp)

end Dissertation.Phase2.Compounds.Atan
