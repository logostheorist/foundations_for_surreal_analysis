import SurrealAnalysis.Transfer.P2WitnessModels

/-! Finite subdiagrams as genuine quantifier-free formulas. All
function values, including nullary values, and both signs of every
relation are retained. Relabeling needs only the finite support. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure ClusterH
variable {L : Language.{u,u}} {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C]

section
open scoped Classical

def literal : Test L B → L.Formula B
  | .eq a b =>
    let l : L.Formula B := Term.equal (.var a) (.var b)
    if a = b then l else l.not
  | .fn f x => Term.equal (.var (funMap f x)) (.func f fun i => .var (x i))
  | .rel r x =>
    let l := r.formula fun i => .var (x i)
    if RelMap r x then l else l.not

def diagram (s : Finset (Test L B)) : L.Formula B :=
  BoundedFormula.iInf s literal

theorem literal_qf (d : Test L B) : (literal d).IsQF := by
  cases d with
  | eq a b =>
    unfold literal
    dsimp only
    split
    · exact (BoundedFormula.IsAtomic.equal _ _).isQF
    exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  | fn f x => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | rel r x =>
    unfold literal
    dsimp only
    split
    · exact (BoundedFormula.IsAtomic.rel _ _).isQF
    exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

theorem qf_conjunction {α β : Type*} (s : Finset β) (f : β → L.Formula α)
    (h : ∀ i, (f i).IsQF) : (BoundedFormula.iInf s f).IsQF := by
  unfold BoundedFormula.iInf
  induction s.toList with
  | nil => exact .top
  | cons t _ ih => exact (h t).inf ih

theorem diagram_qf (s : Finset (Test L B)) : (diagram s).IsQF :=
  qf_conjunction _ _ literal_qf

theorem literal_iff (d : Test L B) (p : B → A) :
    (literal d).Realize p ↔ Holds p d := by
  cases d with
  | eq a b =>
    by_cases h : a = b <;> simp [literal,Holds,h]
  | fn f x => rw [literal,Formula.realize_equal]; rfl
  | rel r x =>
    by_cases h : RelMap r x
    · simp only [literal,h,if_true,Formula.realize_rel,Holds,iff_true]
      rfl
    · simp only [literal,h,if_false,Formula.realize_not,Formula.realize_rel,Holds,iff_false]
      rfl

theorem diagram_iff (s : Finset (Test L B)) (p : B → A) :
    (diagram s).Realize p ↔ ∀ d ∈ s, Holds p d := by
  rw [diagram,Formula.Realize,BoundedFormula.realize_iInf]
  exact forall_congr' fun d => forall_congr' fun _ => literal_iff d p

theorem diagram_self (s : Finset (Test L B)) : (diagram s).Realize id := by
  rw [diagram_iff]
  intro d _
  cases d <;> rfl

theorem agree_on_vars {α : Type*} (φ : L.Formula α) (p q : α → A)
    (h : ∀ a ∈ φ.freeVarFinset, p a = q a) : φ.Realize p ↔ φ.Realize q := by
  have e : (fun x : φ.freeVarFinset => p x.val) = fun x => q x.val :=
    funext fun x => h _ x.property
  unfold Formula.Realize
  rw [← BoundedFormula.realize_restrictFreeVar Set.Subset.rfl,
      ← BoundedFormula.realize_restrictFreeVar (φ := φ) (v := q) Set.Subset.rfl]
  exact iff_of_eq (congrArg (fun f =>
    (φ.restrictFreeVar (Set.inclusion Set.Subset.rfl)).Realize f default) e)

theorem code_vars {α : Type*} [Nonempty α] (φ : L.Formula α) :
    ∃ (n : ℕ) (ix : α → Fin n) (read : Fin n → α),
      ∀ a ∈ φ.freeVarFinset, read (ix a) = a := by
  let s := φ.freeVarFinset
  let e := Fintype.equivFin (Option ↥s)
  exact ⟨_,fun a => e (if h : a ∈ s then some ⟨a,h⟩ else none),
    fun i => ((e.symm i).map Subtype.val).getD (Classical.arbitrary α),
    fun _ h => by simp [dif_pos (show _ ∈ s from h)]⟩

def ExistentiallyClosed (f : A ↪[L] B) :=
  ∀ q : Matrix L, q.formula.IsQF → ∀ x : Fin q.params → A,
    (∃ y, Sat q (f ∘ x) y) → ∃ y, Sat q x y

theorem finite_retraction [Nonempty A] [Nonempty B] {f : A ↪[L] B}
    (ec : ExistentiallyClosed f) (s : Finset (Test L B)) :
    ∃ p : B → A, (∀ a, p (f a) = a) ∧ ∀ t ∈ s, Holds p t := by
  obtain ⟨n,ix,read,onVars⟩ := code_vars (diagram s)
  let x : Fin n → A := Function.invFun f ∘ read
  let slots : B → Fin n ⊕ Fin n := fun b =>
    if b ∈ Set.range f then .inl (ix b) else .inr (ix b)
  let m : Matrix L := ⟨n,n,(diagram s).relabel slots⟩
  have h : Sat m (f ∘ x) read := by
    unfold Sat m
    dsimp only
    rw [Formula.realize_relabel]
    apply (agree_on_vars _ _ id ?_).mpr (diagram_self s)
    intro b hb
    by_cases l : b ∈ Set.range f
    · simp only [slots,l,if_true,Function.comp_apply,Sum.elim_inl,x,onVars b hb,id_eq]
      exact Function.invFun_eq l
    simp only [slots,l,if_false,Function.comp_apply,Sum.elim_inr,onVars b hb,id_eq]
  obtain ⟨y,hy⟩ := ec m ((diagram_qf s).relabel _) x ⟨read,h⟩
  unfold Sat m at hy
  dsimp only at hy
  rw [Formula.realize_relabel] at hy
  let p : B → A := fun b => if b ∈ Set.range f then Function.invFun f b else y (ix b)
  refine ⟨p,fun a => ?_,(diagram_iff s p).mp ?_⟩
  · exact (if_pos (Set.mem_range_self a)).trans (Function.leftInverse_invFun f.injective a)
  apply (agree_on_vars _ _ _ ?_).mp hy
  intro b hb
  by_cases l : b ∈ Set.range f <;> simp only [slots,p,x,l,onVars b hb,Function.comp_apply,if_true,if_false,
    Sum.elim_inl,Sum.elim_inr]

end
end Dissertation.Phase2.Witness
