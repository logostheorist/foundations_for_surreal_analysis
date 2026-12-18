import SurrealAnalysis.Preimages.P2WitnessHeights
import SurrealAnalysis.Witnesses.P2WitnessProper

/-! Prescribed cuts, actual canonical exhaustion, and endpoints
under trace. None of these assertions deduces initiality of the
image of an arbitrary embedding. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Witness
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open Dissertation.SurdReview Dissertation.B060 Dissertation.B025

def signTree : ClusterH.Tree.{u} Surreal.{u} where
  day := length
  L x := (canonical x).L
  R x := (canonical x).R
  inc := Extends
  small x := stage_small _ (length x) fun _ h => by
    rcases h with h|h <;> exact prior_shorter h.1
  earlier _ _ h := by rcases h with h|h <;> exact prior_shorter h.1
  between x := (canonical_presents x).1
  cone _ _ h := canonical_interval.mp h

theorem exhaust (S : Ordinal.{u} → Set Surreal.{u}) (grow : Monotone S)
    (initial : ∀ i x y, Prior x y → y ∈ S i → x ∈ S i)
    (separate : ∀ i x, (∀ y, Prior y x → y ∈ S i) →
      ∃ j ≥ i, ∃ y ∈ S j, Between (canonical x) y) :
    ∀ x, ∃ i, x ∈ S i := by
  apply ClusterH.exhaust signTree S grow
  · intro i x y h p
    by_cases e : x = y
    · exact e.symm ▸ p
    exact initial i x y ⟨h,e⟩ p
  intro i x h
  apply separate i x
  intro y p
  exact h (p.2.lt_or_lt.elim (fun l => .inl ⟨p,l⟩) (fun l => .inr ⟨p,l⟩))

theorem exhaust_images {L : Language.{u,u}} [L.Structure Surreal.{u}]
    (M : Ordinal.{u} → Type u) [∀ i, L.Structure (M i)] (e : ∀ i, M i ↪[L] Surreal.{u})
    (j : ∀ i k, i ≤ k → M i ↪[L] M k)
    (coherent : ∀ i k (l : i ≤ k) x, e k (j i k l x) = e i x)
    (initial : ∀ i x y, Prior x y → y ∈ Set.range (e i) → x ∈ Set.range (e i))
    (separate : ∀ i x, (∀ y, Prior y x → y ∈ Set.range (e i)) →
      ∃ k ≥ i, ∃ b, Between (canonical x) (e k b)) :
    ∀ x, ∃ i b, e i b = x := by
  apply exhaust (fun i => Set.range (e i)) _ initial
  · intro i x h
    obtain ⟨k,l,b,p⟩ := separate i x h
    exact ⟨k,l,_,Set.mem_range_self b,p⟩
  rintro i k l _ ⟨x,rfl⟩
  exact ⟨_,coherent i k l x⟩

open ClusterH in
theorem prescribed {L : Language.{u,u}} {A : Type u} [L.Structure A] [LinearOrder A]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]
    (R : L.Relations 2) (order : ∀ a b : A, RelMap R ![a,b] ↔ a < b)
    {I : Type v} (l r : I → Set A) (sep : ∀ i, ∀ a ∈ l i, ∀ b ∈ r i, a < b) :
    ∃ (M : Type u) (_s : L.Structure M) (e : A ↪ₑ[L] M) (d : I → M),
      ∀ i, (∀ a ∈ l i, RelMap R ![e a,d i]) ∧ (∀ b ∈ r i, RelMap R ![d i,e b]) := by
  let U := fine (Finset A)
  obtain ⟨_,f,h⟩ := cuts L A l r sep
  have rel (x y : Finset A → A) (t : ∀ᶠ s in U, x s < y s) :
      RelMap R ![(x : Power U A),(y : Power U A)] := by
    let p : Fin 2 → Finset A → A := ![x,y]
    rw [show ![(x : Power U A),(y : Power U A)] = fun i => (p i : Power U A) by
      funext i; fin_cases i <;> rfl]
    apply (relMap_quotient_mk' ((U : Filter (Finset A)).productSetoid (fun _ => A)) R p).mpr
    apply t.mono
    intro s k
    change RelMap R (fun i => p i s)
    rw [show (fun i => p i s) = ![x s,y s] by funext i; fin_cases i <;> rfl]
    exact (order _ _).mpr k
  exact ⟨_,_,diag L A U,fun i => f i,fun i =>
    ⟨fun a ha => rel (fun _ => a) _ ((h i).1 a ha),
      fun b hb => rel _ (fun _ => b) ((h i).2 b hb)⟩⟩

section Endpoints
variable {B : Type*} [LinearOrder B] {A X : Set B} {s : A}

theorem upper_trace (p : IsLUB X s.val) :
    IsLUB (Subtype.val ⁻¹' X : Set A) s ↔ ∀ t : A,
      (∃ x ∈ X, t.val < x) → ∃ x ∈ X ∩ A, t.val < x := by
  constructor
  · rintro a t ⟨x,k,l⟩
    obtain ⟨y,h,g,_⟩ := a.exists_between (show t < s from l.trans_le (p.1 k))
    exact ⟨_,⟨h,y.property⟩,g⟩
  intro h
  refine ⟨fun _ q => p.1 q,?_⟩
  intro b k
  by_contra! l
  obtain ⟨x,i,j,_⟩ := p.exists_between l
  obtain ⟨y,g,d⟩ := h b ⟨x,i,j⟩
  exact d.not_le (k (a := ⟨y,g.2⟩) g.1)

theorem lower_trace (p : IsGLB X s.val) :
    IsGLB (Subtype.val ⁻¹' X : Set A) s ↔ ∀ t : A,
      (∃ x ∈ X, x < t.val) → ∃ x ∈ X ∩ A, x < t.val :=
  upper_trace (B := Bᵒᵈ) (A := OrderDual.ofDual ⁻¹' A)
    (s := ⟨_,s.property⟩) p.dual

theorem isolated {a b : A} {y : B} (p : X ∩ Set.Ioo a.val b.val = {y})
    (refl : (X ∩ Set.Ioo a.val b.val).Nonempty →
      (X ∩ Set.Ioo a.val b.val ∩ A).Nonempty) : y ∈ A := by
  rw [p] at refl
  obtain ⟨z,rfl,h⟩ := refl (Set.singleton_nonempty _)
  exact h

end Endpoints
end Dissertation.Phase2.Witness
