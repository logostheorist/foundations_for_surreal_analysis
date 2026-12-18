import SurrealAnalysis.Marker.P2MarkerTypes

/-! Realize a joint type over the original parameter list in an elementary
extension of the entire given model. Finite simultaneous realizations
are chosen in the base before passing to an ultrapower. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Marker
open FirstOrder FirstOrder.Language ClusterH Filter
open scoped Classical
variable {L : Language.{u,u}} {M N I : Type u} [L.Structure M] [L.Structure N]
  {n : ℕ}

theorem Same.all_formulas {a : I → N} {b : I → M} (h : Same L a b)
    (φ : L.Formula I) : φ.Realize b ↔ φ.Realize a := by
  cases isEmpty_or_nonempty I with
  | inl e =>
    let f : I → Fin 0 := isEmptyElim
    have s := h (φ.relabel f) Fin.elim0
    rw [Formula.realize_relabel,Formula.realize_relabel] at s
    convert s using 2
  | inr e =>
    obtain ⟨k,f,g,s⟩ := Witness.code_vars φ
    have t := h (φ.relabel f) g
    rw [Formula.realize_relabel,Formula.realize_relabel] at t
    exact (Witness.agree_on_vars φ b _ (fun i p => congrArg b (s i p).symm)).trans
      (t.trans (Witness.agree_on_vars φ _ a (fun i p => congrArg a (s i p))))

def signed (z : I ⊕ Fin n → N) (φ : L.Formula (I ⊕ Fin n)) :=
  if φ.Realize z then φ else φ.not

theorem signed_iff (z : I ⊕ Fin n → N) (φ : L.Formula (I ⊕ Fin n))
    (w : I ⊕ Fin n → M) : (signed z φ).Realize w ↔ (φ.Realize w ↔ φ.Realize z) := by
  by_cases h : φ.Realize z <;> simp [signed,h]

theorem local_tuple (z : I ⊕ Fin n → N) (b : I → M) (h : Same L (z ∘ Sum.inl) b)
    (s : Finset (L.Formula (I ⊕ Fin n))) :
    ∃ y : Fin n → M, ∀ φ ∈ s, φ.Realize (Sum.elim b y) ↔ φ.Realize z := by
  let q : L.Formula (I ⊕ Fin n) := BoundedFormula.iInf s (signed z)
  have e : (q.iExs id).Realize (z ∘ Sum.inl) := by
    rw [Formula.realize_iExs]
    refine ⟨z ∘ Sum.inr,?_⟩
    have eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
      funext i
      cases i <;> rfl
    rw [eq]
    unfold q Formula.Realize
    rw [BoundedFormula.realize_iInf]
    exact fun φ _ => (signed_iff z φ z).mpr Iff.rfl
  have t := (h.all_formulas _).mpr e
  rw [Formula.realize_iExs] at t
  obtain ⟨y,a⟩ := t
  unfold q Formula.Realize at a
  rw [BoundedFormula.realize_iInf] at a
  exact ⟨y,fun φ p => (signed_iff _ _ _).mp (a φ p)⟩

abbrev Extension (L : Language.{u,u}) (M I : Type u) (n : ℕ) :=
  Power (fine (Finset (L.Formula (I ⊕ Fin n)))) M

theorem realize_over [Nonempty M] (b : I → M)
    (p : (L.completeTheory M).CompleteType (I ⊕ Fin n)) (h : Over L b p) :
    ∃ e : M ↪ₑ[L] Extension L M I n, ∃ y : Fin n → Extension L M I n,
      ∀ φ : L.Formula (I ⊕ Fin n), φ.Realize (Sum.elim (e ∘ b) y) ↔
        Formula.equivSentence φ ∈ p := by
  obtain ⟨A,z,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  choose f spec using local_tuple z b ((over_iff b z).mp h)
  let U := fine (Finset (L.Formula (I ⊕ Fin n)))
  let d := diag L M U
  let g := fun i s => Sum.elim b (f s) i
  let y : Fin n → Power U M := fun i => (fun s => f s i)
  refine ⟨d,y,fun φ => ?_⟩
  have eq : Sum.elim (d ∘ b) y = fun i => (g i : Power U M) := by
    funext i
    cases i <;> rfl
  rw [eq,Theory.CompleteType.formula_mem_typeOf,
    Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) φ g]
  exact (eventually_congr ((above ({φ} : Finset _)).mono fun s hs =>
    spec s φ (hs (Finset.mem_singleton_self φ)))).trans eventually_const

theorem over_extension [Nonempty M] (b : I → M)
    (p : (L.completeTheory M).CompleteType (I ⊕ Fin n)) :
    Over L b p ↔ ∃ (B : Type u) (_ : L.Structure B) (e : M ↪ₑ[L] B)
      (y : Fin n → B), ∀ φ : L.Formula (I ⊕ Fin n),
      φ.Realize (Sum.elim (e ∘ b) y) ↔ Formula.equivSentence φ ∈ p := by
  constructor
  · intro h
    obtain ⟨e,y,r⟩ := realize_over b p h
    exact ⟨_,_,e,y,r⟩
  · rintro ⟨B,s,e,y,r⟩ k φ i
    rw [← r,Formula.realize_relabel]
    exact e.map_formula φ (b ∘ i)

end Dissertation.Phase2.Marker
