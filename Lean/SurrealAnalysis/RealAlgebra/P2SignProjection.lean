import SurrealAnalysis.RealAlgebra.P2SignConditions

/-! Coordinate images over the original coefficient field. The geometric
input is quantifier elimination in the polynomial sign language. -/
noncomputable section
namespace Dissertation.Positiv
open MvPolynomial
variable {k K : Type*} [LinearOrderedField k] [LinearOrderedField K] {n m : ℕ}

/-- A block of existential variables, with a finite Boolean combination
of sign tests. Left variables are free and right variables are bound. -/
inductive Tests (k : Type*) [LinearOrderedField k] (σ : Type) where
  | lt (p : MvPolynomial σ k)
  | eq (p : MvPolynomial σ k)
  | gt (p : MvPolynomial σ k)
  | neg (p : Tests k σ)
  | conj (p q : Tests k σ)

variable {σ : Type}
def Tests.holds (j : k →+* K) (x : σ → K) : Tests k σ → Prop
  | .lt p => eval₂Hom j x p < 0
  | .eq p => eval₂Hom j x p = 0
  | .gt p => 0 < eval₂Hom j x p
  | .neg p => ¬ holds j x p
  | .conj p q => holds j x p ∧ holds j x q

variable {j : k →+* K}

theorem Tests.sign_set (p : Tests k (Fin n)) :
    Semialgebraic j {x | p.holds j x} := by
  induction p with
  | lt p => exact .lt p
  | eq p => exact .eq p
  | gt p => exact .gt p
  | neg _ ih => exact .compl ih
  | conj _ _ a b => exact .inter a b

def SignElimination (j : k →+* K) := ∀ n m : ℕ, ∀ p : Tests k (Fin m ⊕ Fin n),
  ∃ q : Tests k (Fin m), ∀ y : Fin m → K,
    q.holds j y ↔ ∃ x : Fin n → K, p.holds j (Sum.elim y x)

theorem bind_inputs {X : Set (Fin n → K)} (h : Semialgebraic j X) (m : ℕ) :
    ∃ p : Tests k (Fin m ⊕ Fin n), ∀ y x, p.holds j (Sum.elim y x) ↔ x ∈ X := by
  induction h with
  | lt p => exact ⟨.lt (rename Sum.inr p),fun _ _ => by rw [Tests.holds,eval₂Hom_rename]; rfl⟩
  | eq p => exact ⟨.eq (rename Sum.inr p),fun _ _ => by rw [Tests.holds,eval₂Hom_rename]; rfl⟩
  | gt p => exact ⟨.gt (rename Sum.inr p),fun _ _ => by rw [Tests.holds,eval₂Hom_rename]; rfl⟩
  | compl _ ih =>
    obtain ⟨p,a⟩ := ih
    exact ⟨.neg p,fun y x => not_congr (a y x)⟩
  | inter _ _ ih ik =>
    obtain ⟨p,a⟩ := ih
    obtain ⟨q,b⟩ := ik
    exact ⟨.conj p q,fun y x => and_congr (a y x) (b y x)⟩

theorem coordinate_graph (f : Fin m → Fin n) (s : Finset (Fin m)) :
    ∃ p : Tests k (Fin m ⊕ Fin n), ∀ (y : Fin m → K) (x : Fin n → K),
      p.holds j (Sum.elim y x) ↔ ∀ i ∈ s, y i = x (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.eq 0,fun _ _ => by simp [Tests.holds]⟩
  | @insert i s _ ih =>
    obtain ⟨p,h⟩ := ih
    refine ⟨.conj (.eq (X (.inl i) - X (.inr (f i)))) p,fun y x => ?_⟩
    simp [Tests.holds,h,map_sub,eval₂Hom_X',sub_eq_zero]

theorem coordinate_image (qe : SignElimination j) {A : Set (Fin n → K)}
    (h : Semialgebraic j A) (f : Fin m → Fin n) :
    Semialgebraic j ((fun x => x ∘ f) '' A) := by
  obtain ⟨p,hp⟩ := bind_inputs h m
  obtain ⟨g,hg⟩ := coordinate_graph (j := j) f Finset.univ
  obtain ⟨q,hq⟩ := qe n m (.conj p g)
  convert q.sign_set (j := j) using 1
  ext y
  simp only [Set.mem_image,Set.mem_setOf_eq,hq,Tests.holds,hp,hg,Finset.mem_univ,
    forall_true_left,funext_iff,Function.comp_apply]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => eq_comm

end Dissertation.Positiv
