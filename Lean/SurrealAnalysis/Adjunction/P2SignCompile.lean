import SurrealAnalysis.Adjunction.P2CompoundRecursion
import SurrealAnalysis.Ancestors.GeneticBoundedness

/-! Compile the displayed slot grammar into B050's canonical language.
The temporary symbol type can be large. The checked support extraction
shrinks an adjunction after all literal occurrences have been included. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Signs.Compile
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.Phase2.Compounds.Syntax
open scoped Dissertation.Phase2.Cuesta
variable {n k : ℕ} {I : Type u} {ar : I → ℕ} {b : Bool} {s : Set (Slot n)}
    {G : ∀ i, Op.{u} (ar i)} {f g : Op.{u} n} {S : Stock.{u}}

abbrev Target (S : Stock.{u}) (f : Op.{u} n) (s : Set (Slot n)) :=
  Expr (ar := fun i : Symbols S => i.val.1) (fun i => i.val.2) f (mask s)

def Literals (S : Stock.{u}) := ∀ c : Surreal.{u}, S 0 (fun _ => c)

theorem earlier {z : Op.{u} k} (h : S _ z) (v : Fin k → Eval (mask s))
    (t : ∀ i, Target S f s (v i)) : Target S f s (fun x a => z (fun i => v i x a)) :=
  Expr.app (I := Symbols S) (ar := fun i => i.val.1) (G := fun i => i.val.2)
    ⟨⟨k,z⟩,h⟩ v t

theorem literal (l : Literals S) (c : Surreal.{u}) :
    Target S f s (fun _ _ => c) :=
  earlier (l c) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem used_slot (j : Slot n) (h : j ∈ s) :
    Target S f s (fun _ a => supply a j) := by
  rcases j with ⟨i,_|_⟩
  · simp only [supply,dif_pos h]
    exact .left ⟨i,h⟩
  simp only [supply,dif_pos h]
  exact .right ⟨i,h⟩

theorem generator (ops : ∀ i, S _ (G i)) (ok : b = true → g = f)
    (a : Generator n ar b) (h : a.slots ⊆ s) :
    Target S f s (fun x t => a.value G g x (supply t)) := by
  cases a with
  | earlier i take =>
    exact earlier (ops i) (fun j _ t => supply t (take j))
      (fun j => used_slot _ (h ⟨j,rfl⟩))
  | call e p =>
    rw [ok e]
    refine Expr.call (fun x t => p.tuple x (supply t)) ?_ ?_
    · intro x t i
      simp only [Pattern.tuple]
      split
      · exact ⟨le_rfl,fun _ _ => rfl⟩
      next b e => exact (assigned_prior t (i,b) (h e)).1
    intro x t eq
    obtain ⟨i,b,q⟩ := p.changes
    exact (assigned_prior t (i,b) (h q)).2 (by simpa only [Pattern.tuple,q] using congrFun eq i)

theorem polynomial {A : Type v} (l : Literals S) (read : A → Set (Slot n))
    (v : A → Eval (mask s)) (t : ∀ i, read i ⊆ s → Target S f s (v i))
    (p : Polynomial.{u,v} A) (h : p.slots read ⊆ s) :
    Target S f s (fun x a => p.value (fun i => v i x a)) := by
  induction p with
  | lit c => exact literal l c
  | gen i => exact t i h
  | add _ _ p q => exact .add (p (Set.subset_union_left.trans h)) (q (Set.subset_union_right.trans h))
  | sub _ _ p q => exact .sub (p (Set.subset_union_left.trans h)) (q (Set.subset_union_right.trans h))
  | mul _ _ p q => exact .mul (p (Set.subset_union_left.trans h)) (q (Set.subset_union_right.trans h))

theorem finite_sum (l : Literals S) (v : Fin k → Eval (mask s))
    (t : ∀ i, Target S f s (v i)) (A : Finset (Fin k)) :
    Target S f s (fun x a => ∑ i ∈ A, v i x a) := by
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (literal (f := f) (s := s) l 0)
  | @insert i A h ih =>
    simp only [Finset.sum_insert h]
    exact .add (t i) ih

theorem affine (l : Literals S) (ops : ∀ i, S _ (G i)) (ok : b = true → g = f)
    (a : Affine n ar b) (h : a.slots ⊆ s) :
    Target S f s (fun x t => a.value G g x (supply t)) := by
  let c := fun (p : Coeff n ar b) (x : Inputs.{u} n) (t : Choices (mask s) x) =>
    p.value (Generator.value G g x (supply t))
  have t (p : Coeff n ar b) (u : p.slots Generator.slots ⊆ s) : Target S f s (c p) :=
    polynomial l Generator.slots (fun i x t => Generator.value G g x (supply t) i)
      (generator ops ok) p u
  refine .add (t a.c₁ (fun _ e => h (.inl e))) (.mul (t a.c₂
    (fun _ e => h (.inr (.inl e)))) (earlier (ops a.op) (fun i x u =>
      (∑ j, c (a.matrix i j) x u * x j) + c (a.bias i) x u) ?_))
  intro i
  refine .add (finite_sum l (fun j x u => c (a.matrix i j) x u * x j) ?_ _)
    (t _ (fun _ e => h (.inr (.inr (.inr ⟨i,e⟩)))))
  intro j
  exact .mul (t _ (fun _ e => h (.inr (.inr (.inl ⟨i,j,e⟩))))) (.coord j)

theorem fraction (l : Literals S) (ops : ∀ i, S _ (G i))
    (t : Fraction n ar) (p : t.Positive G) :
    Target S f t.slots (fun x a => t.value G f x (supply a)) := by
  have nz (x : Inputs n) (a : Choices (mask t.slots) x) : t.den G x (supply a) ≠ 0 :=
    (p x _ (Compounds.Eval.canonical_input x) a).ne'
  refine Expr.div (polynomial l Affine.slots (fun i x a => Affine.value G f x (supply a) i)
    (affine l ops (fun _ => rfl)) t.numerator Set.subset_union_left)
    (polynomial l Affine.slots (fun i x a => Affine.value G (fun _ => 0) x (supply a) i)
      (affine l ops (fun h => by contradiction)) t.denominator Set.subset_union_right) nz ?_
  intro x a
  exact div_mul_cancel₀ _ (nz x a)

def family (l : Literals S) (ops : ∀ i, S _ (G i)) (T : Compounds.Syntax.Family n ar)
    (p : ∀ i, (T.term i).Positive G) (f : Op.{u} n) :
    Genetic.Family (ar := fun i : Symbols S => i.val.1) (fun i => i.val.2) f :=
  ⟨T.index,fun i => mask (T.term i).slots,fun i x a => (T.term i).value G f x (supply a),
    fun i => fraction l ops _ (p i)⟩

theorem canonical_step (l : Literals S) (ops : ∀ i, S _ (G i))
    (T : Compounds.Syntax.Rule n ar) (p : Accepted G T f) : CanonicalStep S f := by
  exact ⟨⟨family l ops T.left p.2.1.1 f,family l ops T.right p.2.1.2 f,
    fun x => (p.2.2 x _ (Compounds.Eval.canonical_input x)).1,
    fun x => (p.2.2 x _ (Compounds.Eval.canonical_input x)).2⟩⟩

theorem admitted (t : Generated f) : Admitted f := by
  induction t with
  | literal c => exact ⟨.literal c⟩
  | coord i => exact ⟨.coord i⟩
  | comp _ _ p q => exact ⟨.comp (Classical.choice p) (fun i => Classical.choice (q i))⟩
  | adj T _ p ih =>
    exact admitted_closed.2.2 _ _ (canonical_step (fun c => ⟨.literal c⟩) ih T p)

end Dissertation.Phase2.Signs.Compile
