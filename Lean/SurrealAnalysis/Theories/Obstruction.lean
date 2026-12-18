import SurrealAnalysis.Theories.Diagrams
import SurrealAnalysis.Transfer.Avoidance

open FirstOrder FirstOrder.Language Filter ClusterH
noncomputable section
namespace B064
universe u
variable {L : Language.{u,u}} {A : Type u} [L.Structure A] [Nonempty A]

/-- Interface to the semialgebraic part of the proof. Q is the existential
one-variable formula asking for a mark at the specified displacement. -/
def Selection (x : A) (Q : L.Formula Unit) (a b : ℝ) : Prop :=
  ∀ s : Finset (Test L A), ∃ (k : ℕ) (w : ℝ → ℝ) (z : Fin k → ℝ → ℝ) (T : ℝ),
    (∃ R, ∀ y > R, ∃ t > T, w t = y) ∧
    (∀ j (n : ℕ), {t | T < t ∧ z j t = n}.Finite) ∧
    ∀ t > T, (∀ j (m : ℕ), z j t ≠ m) →
      (∃ n : ℕ, a < n - w t ∧ n - w t < b) →
      ∃ p : A → A, (∀ d ∈ s, Holds p d) ∧ Q.Realize (fun _ => p x)

abbrev Ext (L : Language.{u,u}) (A : Type u) := Power (fine (Finset (Test L A))) A

theorem moving (x : A) (Q : L.Formula Unit) (a b : ℝ) (ab : a < b)
    (h : Selection x Q a b) :
    ∃ i : A ↪[L] Ext L A, Q.Realize (fun _ => i x) := by
  classical
  have localData (s : Finset (Test L A)) :
      ∃ p : A → A, (∀ d ∈ s, Holds p d) ∧ Q.Realize (fun _ => p x) := by
    obtain ⟨_,w,z,T,ray,fib,ok⟩ := h s
    obtain ⟨t,ht,no,hit⟩ := displacement a b ab w z T ray fib
    exact ok t ht no hit
  choose p hp using localData
  let U := fine (Finset (Test L A))
  obtain ⟨i,hi⟩ := eventual_embedding (L := L) U p
    (fun t => (above ({t} : Finset (Test L A))).mono fun s hs =>
      (hp s).1 t (hs (Finset.mem_singleton_self _)))
  refine ⟨i,?_⟩
  simp only [hi]
  exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => A) Q
    (fun _ s => p s x)).mpr (Eventually.of_forall fun s => (hp s).2)

/-- Two embeddings into copies of a single elementary extension. No commuting
pair into any ordered field carrying the two laws and preserving these
existential witnesses is possible. The target maps need not be injective. -/
theorem span (x : A) (F G : L.Formula Unit) (f : Selection x F 0 (1/4))
    (g : Selection x G (1/4) (1/2)) :
    Nonempty (A ↪ₑ[L] Ext L A) ∧
    ∃ i j : A ↪[L] Ext L A, ∀ (K : Type u) [LinearOrderedField K] (P U : K → K),
      laws P U → ∀ α β : Ext L A → K,
      (∀ y, F.Realize (fun _ => y) → ∃ p, P p = 1 ∧ 0 < p - α y ∧ p - α y < 1/4) →
      (∀ y, G.Realize (fun _ => y) → ∃ q, P q = 1 ∧ 1/4 < q - β y ∧ q - β y < 1/2) →
      ¬ ∀ a, α (i a) = β (j a) := by
  obtain ⟨i,hi⟩ := moving _ _ _ _ (by norm_num) f
  obtain ⟨j,hj⟩ := moving _ _ _ _ (by norm_num) g
  refine ⟨⟨diag L A _⟩,i,j,?_⟩
  intro K _ P U h α β first second eq
  obtain ⟨p,hp,l,m⟩ := first _ hi
  obtain ⟨q,hq,n,r⟩ := second _ hj
  rw [← eq x] at n r
  exact disjoint P U h _ p q hp hq l m n r

/- Only alignment of the two copies of this particular base is needed. -/
omit [Nonempty A] in
theorem align {M N D : Type*} [L.Structure M] [L.Structure N] [L.Structure D]
    (i : A ↪[L] M) (j : A ↪[L] N)
    (univM : Nonempty (M ↪[L] D)) (univN : Nonempty (N ↪[L] D))
    (hom : ∀ a b : A ↪[L] D, ∃ σ : D ≃[L] D, ∀ x, σ (a x) = b x) :
    ∃ (f : M ↪[L] D) (g : N ↪[L] D), ∀ x, f (i x) = g (j x) := by
  obtain ⟨f⟩ := univM
  obtain ⟨g⟩ := univN
  obtain ⟨σ,h⟩ := hom (f.comp i) (g.comp j)
  exact ⟨σ.toEmbedding.comp f,g,h⟩
end B064
