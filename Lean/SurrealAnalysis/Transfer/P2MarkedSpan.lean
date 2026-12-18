import SurrealAnalysis.Transfer.P2MarkedMoves

/-! The incompatible marked extensions. The target only needs the
single universal exclusion sentence of the base. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness.Naturals
open FirstOrder FirstOrder.Language

def window (k : ℕ) : Matrix language.{u} :=
  let x : language.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
  let y : language.Term (Fin 1 ⊕ Fin 1) := .var (.inr 0)
  let num (n : ℕ) : language.Term (Fin 1 ⊕ Fin 1) :=
    .func ⟨Expr.nat n⟩ (fun i => Fin.elim0 i)
  let d : language.Term (Fin 1 ⊕ Fin 1) :=
    .func ⟨Expr.times (.nat 4) (.plus (.var 1) (.neg (.var 0)))⟩ ![x,y]
  ⟨1,1,Term.equal (.func mark (fun _ => y)) (num 1) ⊓
    (binary.formula ![num k,d] ⊓ binary.formula ![d,num (k+1)])⟩

theorem window_qf (k : ℕ) : (window.{u} k).formula.IsQF :=
  BoundedFormula.IsQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF
    (.inf (BoundedFormula.IsAtomic.rel _ _).isQF (BoundedFormula.IsAtomic.rel _ _).isQF)

theorem window_iff {K : Type v} [LinearOrderedField K] (k : ℕ) (x y : Fin 1 → K) :
    Sat (window.{u} k) x y ↔ B064.mark 1 (y 0) = 1 ∧
      (k : K) < 4 * (y 0 - x 0) ∧ 4 * (y 0 - x 0) < (k : K)+1 := by
  unfold Sat window
  dsimp only
  simp only [Formula.realize_inf,Formula.realize_equal,Formula.realize_rel]
  change B064.mark 1 (y 0) = ((1 : ℕ) : K) ∧
    (k : K) < ((4 : ℕ) : K) * (y 0 + -x 0) ∧
    ((4 : ℕ) : K) * (y 0 + -x 0) < ((k+1 : ℕ) : K) ↔ _
  norm_num [sub_eq_add_neg]

variable {M N : Type*} [language.{u}.Structure M] [language.{u}.Structure N]

def Hit (k : ℕ) (x : M) := ∃ y : M, Sat (window.{u} k) (fun _ => x) (fun _ => y)

theorem forward (f : M ↪[language.{u}] N) {x : M} {k : ℕ} (h : Hit.{u} k x) :
    Hit.{u} k (f x) := by
  obtain ⟨y,p⟩ := h
  exact ⟨f y,(sat_agreement f (window_qf k) (fun _ => x) (fun _ => y)).mpr p⟩

theorem leg (tr : FieldTransfer.{u}) (sel : RaySelection base.{u}) (k : ℕ) :
    ∃ i : base.{u} ↪[language.{u+1}] B064.Ext language.{u+1} base.{u},
      Hit.{u+1} k (i distinguished) := by
  let F := (window.{u+1} k).formula.iExs id
  have eq {B : Type (u+1)} [language.{u+1}.Structure B] (x : B) :
      F.Realize (fun _ => x) ↔ Hit.{u+1} k x := by
    unfold F
    rw [Formula.realize_iExs]
    constructor
    · rintro ⟨y,h⟩
      have e : y = fun _ => y (0 : Fin 1) :=
        funext fun i => congrArg y (Subsingleton.elim (α := Fin 1) _ _)
      rw [e] at h
      exact ⟨_,h⟩
    · rintro ⟨y,h⟩
      exact ⟨fun _ => y,h⟩
  have mv : FiniteMove distinguished.{u} F := by
    intro s
    obtain ⟨p,h,n,l,r⟩ := position tr sel (k/4) ((k+1)/4) (by linarith) s
    refine ⟨_,h,(eq _).mpr ⟨n,(window_iff _ _ _).mpr ⟨(mark_iff _).mpr ⟨n,rfl⟩,?_⟩⟩⟩
    have d : (k : ℝ) < 4*(n-p distinguished) := by linarith
    have e : 4*((n : ℝ)-p distinguished) < (k : ℝ)+1 := by linarith
    simpa [map_ofNat] using And.intro (inc_strict.{u} d) (inc_strict.{u} e)
  have absent : ¬ F.Realize (fun _ => distinguished.{u}) := by
    rw [eq]
    rintro ⟨y,h⟩
    obtain ⟨m,l,_⟩ := (window_iff _ _ _).mp h
    obtain ⟨n,rfl⟩ := (mark_iff _).mp m
    have := unlimited.{u} n
    linarith [Nat.cast_nonneg (α := base.{u}) k]
  obtain ⟨i,h,_⟩ := non_elementary absent mv
  exact ⟨i,(eq _).mp h⟩

def slots (i : Fin 3) : Fin 1 ⊕ Fin 1 → Fin 3 ⊕ Fin 0 :=
  Sum.elim (fun _ => .inl 0) (fun _ => .inl i)

def exclude : Matrix language.{u} :=
  ⟨3,0,((window 0).formula.relabel (slots 1) ⊓
    (window 1).formula.relabel (slots 2)).not⟩

theorem exclude_qf : exclude.{u}.formula.IsQF := by
  apply BoundedFormula.IsQF.not
  apply BoundedFormula.IsQF.inf
  · exact (window_qf 0).relabel (Sum.inl ∘ slots 1)
  · exact (window_qf 1).relabel (Sum.inl ∘ slots 2)

theorem exclude_iff : M ⊨ sentence exclude.{u} ↔
    ∀ x : M, Hit.{u} 0 x → Hit.{u} 1 x → False := by
  rw [sentence_iff]
  have e (x : Fin 3 → M) (z : Fin 0 → M) :
      Sat exclude.{u} x z ↔ ¬ (Sat (window.{u} 0) (fun _ => x 0) (fun _ => x 1) ∧
        Sat (window.{u} 1) (fun _ => x 0) (fun _ => x 2)) := by
    unfold Sat exclude
    dsimp only
    rw [Formula.realize_not,Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
    have r (i : Fin 3) : Sum.elim x z ∘ slots i =
        Sum.elim (fun _ => x 0) (fun _ => x i) := by
      funext j
      cases j <;> rfl
    rw [r,r]
    rfl
  constructor
  · rintro h x ⟨y,l⟩ ⟨z,r⟩
    obtain ⟨t,a⟩ := h ![x,y,z]
    exact (e _ t).mp a ⟨l,r⟩
  · intro h x
    exact ⟨Fin.elim0,(e x _).mpr fun a => h _ ⟨_,a.1⟩ ⟨_,a.2⟩⟩

theorem separated : base.{u} ⊨ sentence exclude.{u+1} := by
  apply exclude_iff.mpr
  rintro x ⟨y,l⟩ ⟨z,r⟩
  obtain ⟨m,a,b⟩ := (window_iff _ _ _).mp l
  obtain ⟨n,c,d⟩ := (window_iff _ _ _).mp r
  norm_num at a b c d
  exact B064.disjoint _ _ (B064.scaled 1 (by norm_num)).1 x y z m n
    (by linarith) (by linarith) (by linarith) (by linarith)

abbrev Extension := B064.Ext language.{u+1} base.{u}

theorem incompatible (tr : FieldTransfer.{u}) (sel : RaySelection base.{u}) :
    ∃ i j : base.{u} ↪[language.{u+1}] Extension.{u},
      ∀ (D : Type v) [language.{u+1}.Structure D],
      D ⊨ sentence exclude.{u+1} →
      ∀ f g : Extension.{u} ↪[language.{u+1}] D, ¬ ∀ x, f (i x) = g (j x) := by
  obtain ⟨i,a⟩ := leg tr sel 0
  obtain ⟨j,b⟩ := leg tr sel 1
  refine ⟨i,j,?_⟩
  intro D _ p f g e
  have h := forward f a
  rw [e] at h
  exact (exclude_iff.mp p) _ h (forward g b)

theorem both_models : Extension.{u} ⊨ language.{u+1}.completeTheory base.{u} ∧
    Extension.{u} ⊨ trueFragment language.{u+1} base.{u} :=
  ⟨extension_models _ ((Theory.model_iff _).mpr fun _ p => mem_completeTheory.mp p),
    extension_models _ (self_fragment _ _)⟩

theorem excludes (h : M ⊨ language.{u}.completeTheory N ∨ M ⊨ trueFragment language.{u} N)
    (p : N ⊨ sentence exclude.{u}) : M ⊨ sentence exclude.{u} := by
  rcases h with h|h
  · exact (Theory.model_iff _).mp h _ (mem_completeTheory.mpr p)
  · exact (Theory.model_iff _).mp h _ ⟨⟨_,exclude_qf,rfl⟩,p⟩

theorem no_alignment (tr : FieldTransfer.{u}) (sel : RaySelection base.{u})
    (D : Type v) [language.{u+1}.Structure D]
    (h : D ⊨ language.{u+1}.completeTheory base.{u} ∨ D ⊨ trueFragment language.{u+1} base.{u})
    (univ : Nonempty (Extension.{u} ↪[language.{u+1}] D)) :
    ¬ ∀ a b : base.{u} ↪[language.{u+1}] D, ∃ σ : D ≃[language.{u+1}] D, ∀ x, σ (a x) = b x := by
  intro hom
  obtain ⟨i,j,bad⟩ := incompatible.{u,v} tr sel
  obtain ⟨f,g,e⟩ := B064.align i j univ univ hom
  exact bad D (excludes h separated) f g e

end Dissertation.Phase2.Witness.Naturals
