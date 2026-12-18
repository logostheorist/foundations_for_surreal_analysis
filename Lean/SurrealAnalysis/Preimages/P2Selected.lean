import SurrealAnalysis.Preimages.P2WitnessHeights

/-! Selected scheme in the fixed expanded language. Supply the field
axioms in AE form and each universal clause after expanding terms and
guards. Designation is a set of positive-arity terms, possibly empty. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness.Selection
open FirstOrder FirstOrder.Language Dissertation.Witness
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]

structure Designated (L : Language.{v,w}) where
  arity : ℕ
  pos : 0 < arity
  term : L.Term (Fin arity)

def onto (g : Designated L) : Matrix L :=
  ⟨1,g.arity,Term.equal (g.term.relabel Sum.inr) (.var (.inl 0))⟩

theorem onto_qf (g : Designated L) : (onto g).formula.IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

theorem onto_iff (g : Designated L) :
    B ⊨ sentence (onto g) ↔ Function.Surjective (g.term.realize (M := B)) := by
  rw [sentence_iff]
  have e (x : Fin 1 → B) (y : Fin g.arity → B) :
      Sat (onto g) x y ↔ g.term.realize y = x 0 := by
    simp [Sat,onto,Formula.realize_equal,Term.realize_relabel,Function.comp_def]
  exact ⟨fun h b => (h (fun _ => b)).imp fun y => (e _ y).mp,
    fun h x => (h (x (0 : Fin 1))).imp fun y => (e x y).mpr⟩

structure Scheme (L : Language.{v,w}) where
  field : L.Theory
  ae : ∀ σ ∈ field, IsAE σ
  universal : Set (Matrix L)
  guards : ∀ q ∈ universal, q.formula.IsQF ∧ q.outputs = 0
  S : Set (Designated L)

variable (s : Scheme L)

def axioms : L.Theory := s.field ∪ (sentence '' s.universal ∪ (sentence ∘ onto) '' s.S)

theorem shape : ∀ σ ∈ axioms s, IsAE σ := by
  rintro σ (h | ⟨q,h,rfl⟩ | ⟨g,_,rfl⟩)
  · exact s.ae _ h
  · exact ⟨q,(s.guards _ h).1,rfl⟩
  · exact ⟨_,onto_qf g,rfl⟩

def Valid (B : Type*) [L.Structure B] := ∀ q ∈ s.universal, B ⊨ sentence q
def Covers (B : Type*) [L.Structure B] :=
  ∀ g ∈ s.S, Function.Surjective (g.term.realize (M := B))

theorem model_iff : B ⊨ axioms s ↔ B ⊨ s.field ∧ Valid s B ∧ Covers s B := by
  rw [Theory.model_iff,Theory.model_iff]
  constructor
  · intro h
    exact ⟨fun σ a => h _ (.inl a),fun q a => h _ (.inr (.inl ⟨q,a,rfl⟩)),
      fun g a => (onto_iff g).mp (h _ (.inr (.inr ⟨g,a,rfl⟩)))⟩
  · rintro ⟨f,v,c⟩ σ (h | ⟨q,h,rfl⟩ | ⟨g,h,rfl⟩)
    · exact f σ h
    · exact v q h
    · exact (onto_iff g).mpr (c g h)

theorem descend (f : A ↪[L] B) (v : Valid s B) : Valid s A := by
  intro q a
  refine matrix_down f (s.guards q a).1 ?_ (v q a)
  intro x h
  obtain ⟨y,k⟩ := h
  have none (i : Fin q.outputs) := (Nat.not_lt_zero i.val) ((s.guards q a).2 ▸ i.isLt)
  refine ⟨fun i => (none i).elim,?_⟩
  convert k using 1
  exact funext fun i => (none i).elim

theorem test (f : A ↪[L] B) (v : Valid s B) (r : A ⊨ s.field) :
    A ⊨ axioms s ↔ Covers s A := by
  rw [model_iff]
  exact ⟨fun h => h.2.2,fun c => ⟨r,descend s f v,c⟩⟩

variable {b : B → Ordinal.{u}} {T : Ordinal.{u}}

theorem projection (f : A ↪[L] B) (full : Whole f b T) (pos : 0 < T)
    (v : Valid s B) (r : A ⊨ s.field) (c : Covers s B) :
    A ⊨ axioms s ↔ ∀ g, ∀ a : g ∈ s.S, ∀ y : A,
      height (tuple b) (fun z => g.term.realize z = f y) (c g a (f y)) < T := by
  rw [test s f v r]
  unfold Covers Function.Surjective
  refine forall_congr' fun g => forall_congr' fun a => forall_congr' fun y => ?_
  rw [inside (tuple_whole full pos g.arity)]
  exact exists_congr fun z => by rw [term_agreement,f.injective.eq_iff]

theorem union_models {I : Type*} [Nonempty I] (D : I → L.Substructure B)
    (dir : Directed (· ≤ ·) D) (cover : ∀ x, ∃ i, x ∈ D i)
    (models : ∀ i, (D i) ⊨ axioms s) : B ⊨ axioms s :=
  directed_union D dir cover _ (shape s) models

end Dissertation.Phase2.Witness.Selection
