import SurrealAnalysis.Witnesses.P2WitnessProfile

/-! Addendum 10, Proposition J. One-witness matrices suffice for the
reverse implication. The forward implication handles arbitrary finite
witness tuples with one common assignment. -/
noncomputable section
universe u v w
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language Dissertation.Witness
variable {L : Language.{v,w}} {A B : Type*} [L.Structure A] [L.Structure B]
  {b : B → Ordinal.{u}} {U T : Ordinal.{u}} {n : ℕ} {f : A ↪[L] B}

def Elementary (f : A ↪[L] B) := ∃ g : A ↪ₑ[L] B, ∀ x, g x = f x

def single : Set (Matrix L) := {q | q.outputs = 1}

def lastSlot (n : ℕ) : Empty ⊕ Fin (n+1) → Fin n ⊕ Fin 1 :=
  Sum.elim Empty.elim (Fin.lastCases (.inr 0) (fun i => .inl i))

def singleMatrix (φ : L.BoundedFormula Empty (n+1)) : Matrix L :=
  ⟨n,1,φ.toFormula.relabel (lastSlot n)⟩

theorem single_sat (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → B) (y : Fin 1 → B) :
    Sat (singleMatrix φ) x y ↔
      φ.Realize default (Fin.snoc x (y 0) : Fin (n+1) → B) := by
  unfold Sat singleMatrix
  dsimp only
  rw [Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have e : (Sum.elim x y ∘ lastSlot n) ∘ Sum.inr =
      (Fin.snoc x (y 0) : Fin (n+1) → B) := by
    funext i
    cases i using Fin.lastCases <;> simp [lastSlot]
  rw [e,Unique.eq_default ((Sum.elim x y ∘ lastSlot n) ∘ Sum.inl)]

theorem reflect_iff {Δ : Set (Matrix L)} (c : Ceiling b U) (t0 : 0 < T)
    (whole : Whole f b T) :
    profile b Δ T ≤ T ↔
      ∀ q ∈ Δ, ∀ x : Fin q.params → A, (∃ y, Sat q (f ∘ x) y) →
        ∃ y : Fin q.outputs → A, Sat q (f ∘ x) (f ∘ y) := by
  rw [profile_iff c]
  constructor
  · intro p q hq x h
    have v := p q hq (f ∘ x) ((tuple_whole whole t0 _ _).mpr ⟨x,rfl⟩) h
    exact (inside (tuple_whole whole t0 _) _ h).mp v
  · intro p q hq x l h
    obtain ⟨a,rfl⟩ := (tuple_whole whole t0 _ _).mp l
    exact (inside (tuple_whole whole t0 _) _ h).mpr (p q hq a h)

theorem elementary_bound (c : Ceiling b U) (t0 : 0 < T) (whole : Whole f b T)
    (el : Elementary f) (Δ : Set (Matrix L)) :
    profile b Δ T ≤ T := by
  obtain ⟨g,e⟩ := el
  have eq : (g : A → B) = f := funext e
  rw [reflect_iff c t0 whole]
  intro q _ x h
  have t := g.map_formula (q.formula.iExs id) x
  rw [eq,Formula.realize_iExs,Formula.realize_iExs] at t
  obtain ⟨y,p⟩ := t.mp h
  have a := (g.map_formula q.formula (Sum.elim x y)).mpr p
  have split : g ∘ Sum.elim x y = Sum.elim (f ∘ x) (f ∘ y) := by
    funext i
    cases i <;> simp [e]
  rw [split] at a
  exact ⟨y,a⟩

theorem bound_elementary {Δ : Set (Matrix L)} (s : single ⊆ Δ) (c : Ceiling b U)
    (t0 : 0 < T) (whole : Whole f b T) (h : profile b Δ T ≤ T) :
    Elementary f := by
  apply (elementary_iff f whole).mp
  intro n φ x P ex
  obtain ⟨a,ha⟩ := ex
  have q := (reflect_iff c t0 whole).mp h (singleMatrix φ) (s rfl) x
    ⟨fun _ => a,(single_sat _ _ _).mpr ha⟩
  obtain ⟨y,hy⟩ := q
  have w := (single_sat _ _ _).mp hy
  exact (inside whole P ⟨a,ha⟩).mpr ⟨y (0 : Fin 1),w⟩

theorem criterion {Δ : Set (Matrix L)} (s : single ⊆ Δ) (c : Ceiling b U)
    (t0 : 0 < T) (whole : Whole f b T) :
    Elementary f ↔ profile b Δ T ≤ T :=
  ⟨fun e => elementary_bound c t0 whole e Δ,bound_elementary s c t0 whole⟩

theorem singles_and_tuples (c : Ceiling b U) (t0 : 0 < T) (whole : Whole f b T) :
    (Elementary f ↔ profile b (single (L := L)) T ≤ T) ∧
    (Elementary f ↔ profile b (Set.univ : Set (Matrix L)) T ≤ T) :=
  ⟨criterion Set.Subset.rfl c t0 whole,criterion (Set.subset_univ _) c t0 whole⟩

end Dissertation.Phase2.Witness
