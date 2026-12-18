import SurrealAnalysis.Ancestors.StageClosure

/-! B061. Compile canonical slot expressions to TupleValue and a small
dependency closure to the previously checked Valid predicate. -/
noncomputable section
universe u v
namespace Dissertation.SurdReview.Genetic
open Dissertation.B060 Ordinal
variable {n k : ℕ} {I J : Type u} {ar : I → ℕ} {br : J → ℕ}
    {G : ∀ i, Op.{u} (ar i)} {H : ∀ j, Op.{u} (br j)} {f : Op.{u} n}

def Available (H : ∀ j, Op.{u} (br j)) (g : Op.{u} k) :=
  ∃ j, (⟨br j,H j⟩ : Σ m, Op.{u} m) = ⟨k,g⟩

theorem available_app {g : Op.{u} k} (h : Available H g) (a : Fin k → Op n)
    (b : ∀ i, Built H (a i)) : Built H (fun x => g (fun j => a j x)) := by
  obtain ⟨j,e⟩ := h
  cases e
  exact .apply j a b

theorem available_term (h : Available H f) : Built H f :=
  available_app h (fun i x => x i) (fun i => .coord i)

private theorem available_value {g : Op.{u} k} (h : Available H g)
    {x : Inputs n} (v : Inputs k) (hv : ∀ i, TupleValue H f x (v i)) :
    TupleValue H f x (g v) := by
  obtain ⟨j,e⟩ := h
  cases e
  exact .apply j v hv

theorem expr_sound (inc : ∀ i, Available H (G i))
    {m : Mask n} {v : Eval m} (h : Expr G f m v) (x : Inputs n) (a : Choices m x) :
    TupleValue H f x (v x a) := by
  induction h with
  | coord i => exact .coord i
  | left i => exact .earlier (i := i.val) (prior_shorter (a.1 i).property.1)
  | right i => exact .earlier (i := i.val) (prior_shorter (a.2 i).property.1)
  | call y h e => exact .call (canonical_call (h x a) (e x a))
  | app i v _ ih => exact available_value (inc i) (fun j => v j x a) ih
  | add _ _ l r => exact .add l r
  | sub _ _ l r => exact .sub l r
  | mul _ _ l r => exact .mul l r
  | div _ _ nz eq l r => exact .quotient l r (nz x a) (eq x a)

def Family.smallRun (s : Family G f) (x : Inputs n) (i : Shrink.{u} (s.Args x)) :=
  s.run x ((equivShrink.{u} (s.Args x)).symm i)

theorem Family.run_sound (s : Family G f) (inc : ∀ i, Available H (G i))
    (x : Inputs n) (i : Shrink.{u} (s.Args x)) : TupleValue H f x (s.smallRun x i) :=
  expr_sound inc (s.syntax_ok _) x _

private theorem Family.all (s : Family G f) (x : Inputs n) (P : Surreal → Prop)
    (t : ∀ i, P (s.smallRun x i)) : ∀ z ∈ Set.range (s.run x), P z := by
  rintro _ ⟨a,rfl⟩
  simpa only [smallRun,Equiv.symm_apply_apply] using t (equivShrink.{u} _ a)

def compile_options (a : Adjunction G f) (inc : ∀ i, Available H (G i)) : TupleOptions H f where
  L x := Shrink.{u} (a.left.Args x)
  R x := Shrink.{u} (a.right.Args x)
  left := a.left.smallRun
  right := a.right.smallRun
  evalL := a.left.run_sound inc
  evalR := a.right.run_sound inc
  lt x _ := (a.between x).1 _ ⟨_,rfl⟩
  gt x _ := (a.between x).2 _ ⟨_,rfl⟩
  simple x t l r := (output_test.mpr ⟨a.between x,a.cofinal x⟩).2 t
    ⟨a.left.all x (· < t) l,a.right.all x (t < ·) r⟩

def rule (p : Presentation f) : Rule.{u} :=
  match p with
  | .literal c => .primitive (length c)
  | .adj _ _ => .recursion
  | _ => .term

def Fits (H : ∀ j, Op.{u} (br j)) (p : Presentation f) :=
  match rule p with
  | .primitive m => IsEmpty J ∧ Invariant f m
  | .term => Built H f
  | .recursion => Nonempty (TupleOptions H f)

theorem compile_node (p : Presentation f)
    (inc : ∀ q ∈ uses p, Available H q.op)
    (empty : uses p = ∅ → IsEmpty J) : Fits H p := by
  unfold Fits
  cases p with
  | literal c => exact ⟨empty rfl,constant_level c⟩
  | coord i => exact Built.coord i
  | add a b | sub a b | mul a b =>
    have l := available_term (inc (node a) (Or.inl rfl))
    have r := available_term (inc (node b) (Or.inr rfl))
    first | exact Built.add l r | exact Built.sub l r | exact Built.mul l r
  | comp g a =>
    exact available_app (inc (node g) (Or.inl rfl)) _
      (fun i => available_term (inc (node (a i)) (Or.inr ⟨i,rfl⟩)))
  | adj a t => exact ⟨compile_options t (fun i => inc (node (a i)) ⟨i,rfl⟩)⟩

/-- A naming is a small enumeration closed under immediate children.
There is no requirement of uniqueness of codes or of interpretations. -/
structure Naming where
  index : Type u
  name : index → Node.{u}
  closed : ∀ i j, edge j (name i) → ∃ k, name k = j

namespace Naming
variable (D : Naming.{u})
def rel (j i : D.index) := edge (D.name j) (D.name i)
def kind (i : D.index) := rule (D.name i).code
def arity (i : D.index) := (D.name i).arity
def interp (i : D.index) : Op (D.arity i) := (D.name i).op

theorem wf : WellFounded D.rel := InvImage.wf D.name syntax_wf

theorem valid (i : D.index) : Valid D.rel D.kind D.interp i := by
  have h : Fits (children D.rel D.interp i) (D.name i).code := by
    apply compile_node
    · intro q hq
      obtain ⟨j,rfl⟩ := D.closed i q hq
      exact ⟨⟨j,hq⟩,rfl⟩
    · intro e
      constructor
      intro j
      have h : D.name j.val ∈ uses (D.name i).code := j.property
      rw [e] at h
      exact h.elim
  unfold Fits at h
  unfold Valid kind
  cases e : rule (D.name i).code with
  | primitive m =>
    rw [e] at h
    exact ⟨fun j d => h.1.false ⟨j,d⟩,h.2⟩
  | term => rw [e] at h; exact h
  | recursion => rw [e] at h; exact h

end Naming

/- The available earlier symbols may be Class-sized. Only the symbols
in the finite derivations of this set of options are needed. -/
section Extract
variable {K : Type v} {width : K → ℕ} {P : ∀ i, Op.{u} (width i)}

theorem expr_support {m : Mask n} {t : Eval m} (h : Expr P f m t) :
    ∃ D : Set K, Small.{u} D ∧ ∀ (J : Type u) (s : J → K), D ⊆ Set.range s →
      Expr (ar := fun j => width (s j)) (fun j => P (s j)) f m t := by
  induction h with
  | coord i => exact ⟨∅,inferInstance,fun _ _ _ => .coord i⟩
  | left i => exact ⟨∅,inferInstance,fun _ _ _ => .left i⟩
  | right i => exact ⟨∅,inferInstance,fun _ _ _ => .right i⟩
  | call y h e => exact ⟨∅,inferInstance,fun _ _ _ => .call y h e⟩
  | app i v _ ih =>
    choose D small ok using ih
    refine ⟨insert i (⋃ j, D j),inferInstance,?_⟩
    intro J s sub
    obtain ⟨a,rfl⟩ := sub (Set.mem_insert _ _)
    exact .app a v (fun j => ok j J s ((Set.subset_iUnion D j).trans
      ((Set.subset_insert _ _).trans sub)))
  | add _ _ l r | sub _ _ l r | mul _ _ l r | div _ _ _ _ l r =>
    obtain ⟨A,sa,ha⟩ := l
    obtain ⟨B,sb,hb⟩ := r
    refine ⟨A ∪ B,inferInstance,?_⟩
    intro J s sub
    have a := ha J s (Set.subset_union_left.trans sub)
    have b := hb J s (Set.subset_union_right.trans sub)
    first | exact .add a b | exact .sub a b | exact .mul a b | exact .div a b (by assumption) (by assumption)

theorem family_support (l : Family P f) :
    ∃ D : Set K, Small.{u} D ∧ ∀ (J : Type u) (s : J → K), D ⊆ Set.range s →
      ∀ k, Expr (ar := fun j => width (s j)) (fun j => P (s j)) f (l.slots k) (l.value k) := by
  choose D small ok using fun i => expr_support (l.syntax_ok i)
  exact ⟨⋃ i, D i,inferInstance,fun J s sub i => ok i J s ((Set.subset_iUnion D i).trans sub)⟩

theorem small_adjunction (a : Adjunction P f) :
    ∃ (J : Type u) (s : J → K), Nonempty
      (Adjunction (ar := fun j => width (s j)) (fun j => P (s j)) f) := by
  obtain ⟨L,sl,l⟩ := family_support a.left
  obtain ⟨R,sr,r⟩ := family_support a.right
  let e := equivShrink.{u} (L ∪ R : Set K)
  let s := fun i => (e.symm i).val
  have all : L ∪ R ⊆ Set.range s := by
    intro i h
    exact ⟨e ⟨i,h⟩,by simp only [s,Equiv.symm_apply_apply]⟩
  exact ⟨_,s,⟨⟨⟨a.left.index,a.left.slots,a.left.value,l _ s (Set.subset_union_left.trans all)⟩,
    ⟨a.right.index,a.right.slots,a.right.value,r _ s (Set.subset_union_right.trans all)⟩,
    a.between,a.cofinal⟩⟩⟩

end Extract

end Dissertation.SurdReview.Genetic
