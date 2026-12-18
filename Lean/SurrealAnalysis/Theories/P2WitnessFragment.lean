import SurrealAnalysis.Witnesses.P2WitnessStructures

/-! Addendum 10. The true universal-existential fragment, downward
transfer and nonempty directed unions of actual substructures. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]
  {b : B → Ordinal.{u}} {U T : Ordinal.{u}} {f : A ↪[L] B} {q : Matrix L}

def sentence (q : Matrix L) : L.Sentence :=
  (q.formula.iExs id).iAlls (Sum.inr : Fin q.params → Empty ⊕ Fin q.params)

theorem sentence_iff (q : Matrix L) :
    B ⊨ sentence q ↔ ∀ x : Fin q.params → B, ∃ y, Sat q x y := by
  unfold sentence Sentence.Realize
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_iExs,Sum.elim_inr,id_eq,Sat]

def IsAE (σ : L.Sentence) := ∃ q : Matrix L, q.formula.IsQF ∧ σ = sentence q
def trueFragment (L : Language.{v,w}) (B : Type*) [L.Structure B] : L.Theory :=
  {σ | IsAE σ ∧ B ⊨ σ}

theorem self_fragment (L : Language.{v,w}) (B : Type*) [L.Structure B] :
    B ⊨ trueFragment L B :=
  (Theory.model_iff _).mpr (fun _ h => h.2)

theorem sat_agreement (f : A ↪[L] B) (h : q.formula.IsQF)
    (x : Fin q.params → A) (y : Fin q.outputs → A) :
    Sat q (f ∘ x) (f ∘ y) ↔ Sat q x y := by
  have t := qf_agreement f h (Sum.elim x y) default
  rw [Unique.eq_default (f ∘ (default : Fin 0 → A)),Sum.comp_elim] at t
  exact t

theorem matrix_down (f : A ↪[L] B) (h : q.formula.IsQF)
    (reflects : ∀ x : Fin q.params → A, (∃ y, Sat q (f ∘ x) y) →
      ∃ y : Fin q.outputs → A, Sat q (f ∘ x) (f ∘ y))
    (truth : B ⊨ sentence q) : A ⊨ sentence q := by
  apply (sentence_iff _).mpr
  intro x
  obtain ⟨y,p⟩ := reflects x ((sentence_iff q).mp truth (f ∘ x))
  exact ⟨y,(sat_agreement f h x y).mp p⟩

def qf : Set (Matrix L) := {m | m.formula.IsQF}

theorem fragment_down (c : Ceiling b U) (t0 : 0 < T) (whole : Whole f b T)
    (h : profile b (qf (L := L)) T ≤ T) : A ⊨ trueFragment L B := by
  rw [Theory.model_iff]
  rintro _ ⟨⟨m,p,rfl⟩,truth⟩
  exact matrix_down f p ((reflect_iff c t0 whole).mp h m p) truth

theorem qf_existential (c : Ceiling b U) (t0 : 0 < T) (whole : Whole f b T) :
    profile b (qf (L := L)) T ≤ T ↔
    ∀ q : Matrix L, q.formula.IsQF → ∀ x : Fin q.params → A,
      (∃ y, Sat q (f ∘ x) y) ↔ ∃ y, Sat q x y := by
  rw [reflect_iff c t0 whole]
  constructor
  · intro h m p x
    constructor
    · intro a
      obtain ⟨y,v⟩ := h m p x a
      exact ⟨y,(sat_agreement f p x y).mp v⟩
    · rintro ⟨y,v⟩
      exact ⟨_,(sat_agreement f p x y).mpr v⟩
  · intro h m p x a
    obtain ⟨y,v⟩ := (h m p x).mp a
    exact ⟨y,(sat_agreement f p x y).mpr v⟩

variable {I : Type*} [Nonempty I] (D : I → L.Substructure B)

theorem tuple_stage (dir : Directed (· ≤ ·) D) (cover : ∀ x, ∃ i, x ∈ D i)
    {n : ℕ} (x : Fin n → B) :
    ∃ i, ∃ y : Fin n → D i, (D i).subtype ∘ y = x := by
  have z (s : Finset (Fin n)) : ∃ i, ∀ j ∈ s, x j ∈ D i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary _,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨i,e⟩ := ih
      obtain ⟨k,l⟩ := cover (x a)
      obtain ⟨j,p,q⟩ := dir i k
      refine ⟨j,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact q l
      · exact p (e _ ht)
  obtain ⟨i,h⟩ := z Finset.univ
  exact ⟨i,fun j => ⟨_,h j (Finset.mem_univ _)⟩,rfl⟩

theorem directed_union (dir : Directed (· ≤ ·) D) (cover : ∀ x, ∃ i, x ∈ D i)
    (S : L.Theory) (ae : ∀ σ ∈ S, IsAE σ) (models : ∀ i, (D i) ⊨ S) :
    B ⊨ S := by
  rw [Theory.model_iff]
  intro σ h
  obtain ⟨m,p,e⟩ := ae σ h
  subst σ
  apply (sentence_iff m).mpr
  intro x
  obtain ⟨i,y,rfl⟩ := tuple_stage D dir cover x
  have truth := (Theory.model_iff _).mp (models i) _ h
  obtain ⟨w,v⟩ := (sentence_iff m).mp truth y
  exact ⟨_,(sat_agreement (D i).subtype p y w).mpr v⟩

theorem scheme_of_fragment (K : L.Theory) (a : A ⊨ K)
    (t : B ⊨ trueFragment L A) (S : L.Theory) (p : A ⊨ S) (k : B ⊨ K)
    (equiv : ∀ σ ∈ S, ∃ τ : L.Sentence, IsAE τ ∧
      (A ⊨ K → (A ⊨ σ ↔ A ⊨ τ)) ∧ (B ⊨ K → (B ⊨ σ ↔ B ⊨ τ))) :
    B ⊨ S := by
  rw [Theory.model_iff]
  intro σ h
  obtain ⟨τ,d,x,y⟩ := equiv σ h
  exact (y k).mpr ((Theory.model_iff _).mp t τ ⟨d,(x a).mp ((Theory.model_iff _).mp p _ h)⟩)

end Dissertation.Phase2.Witness
