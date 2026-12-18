import SurrealAnalysis.Initial.P2B107Coverage
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.ModelTheory.ElementaryMaps

/-! Semantic diagram compactness via actual Mathlib ultrapowers. -/
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
noncomputable section
namespace ClusterH
universe u v
variable {L : Language.{u,u}} {A B C : Type u} [L.Structure A] [L.Structure B]
  [L.Structure C] {I : Type v}

abbrev Power (U : Ultrafilter I) (A : Type u) := (U : Filter I).Product (fun _ => A)

def diag (L : Language.{u,u}) (A : Type u) [L.Structure A] [Nonempty A]
    (U : Ultrafilter I) : A ↪ₑ[L] Power U A where
  toFun x := (fun _ : I => x)
  map_formula' := by
    intro n φ x
    exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => A) φ
      (fun i _ => x i)).trans eventually_const

def fine (D : Type*) [Preorder D] [(atTop : Filter D).NeBot] :=
  Ultrafilter.of (atTop : Filter D)

theorem above {D : Type*} [Preorder D] [(atTop : Filter D).NeBot] (d : D) :
    ∀ᶠ s in fine D, d ≤ s :=
  (eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)

/-- A single ultrapower realizes every set-indexed family of independent cut
requests. Strict comparison is expressed on representatives, i.e. Łoś order. -/
theorem cuts (L : Language.{u,u}) (A : Type u) [L.Structure A] [LinearOrder A]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]
    (l r : I → Set A) (sep : ∀ i, ∀ a ∈ l i, ∀ b ∈ r i, a < b) :
    let U := fine (Finset A)
    Nonempty (A ↪ₑ[L] Power U A) ∧
    ∃ f : I → Finset A → A, ∀ i,
      (∀ a ∈ l i, ∀ᶠ s in U, a < f i s) ∧ (∀ b ∈ r i, ∀ᶠ s in U, f i s < b) := by
  classical
  refine ⟨⟨diag L A _⟩,?_⟩
  have h (i : I) (s : Finset A) :=
    finite_cut (s.filter (· ∈ l i)) (s.filter (· ∈ r i)) (fun a ha b hb =>
      sep i a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2)
  choose f hf using h
  exact ⟨f,fun i => ⟨fun a ha => (above ({a} : Finset A)).mono fun s hs =>
    (hf i s).1 a (Finset.mem_filter.mpr ⟨hs (Finset.mem_singleton_self _),ha⟩),
    fun b hb => (above ({b} : Finset A)).mono fun s hs =>
    (hf i s).2 b (Finset.mem_filter.mpr ⟨hs (Finset.mem_singleton_self _),hb⟩)⟩⟩

/-- These ground tests include nullary symbols. The sign of each relation
literal is determined by the source structure. -/
inductive Test (L : Language.{u,u}) (B : Type u)
  | eq (x y : B)
  | fn {n : ℕ} (f : L.Functions n) (x : Fin n → B)
  | rel {n : ℕ} (r : L.Relations n) (x : Fin n → B)

def Holds (p : B → A) : Test L B → Prop
  | .eq x y => p x = p y ↔ x = y
  | .fn f x => p (funMap f x) = funMap f (p ∘ x)
  | .rel r x => RelMap r (p ∘ x) ↔ RelMap r x

theorem eventual_embedding (U : Ultrafilter I) (p : I → B → A)
    (hp : ∀ t : Test L B, ∀ᶠ i in U, Holds (p i) t) :
    ∃ e : B ↪[L] Power U A, ∀ b, e b = (fun i => p i b : Power U A) := by
  let e : B → Power U A := fun b => (fun i => p i b)
  have inj : Function.Injective e := by
    intro a b h
    have eq : ∀ᶠ i in U, p i a = p i b := Quotient.exact h
    obtain ⟨i,hi,he⟩ := ((hp (.eq a b)).and eq).exists
    exact hi.mp he
  refine ⟨⟨⟨e,inj⟩,?_,?_⟩,fun _ => rfl⟩
  · intro n f x
    exact (Quotient.sound (s := (U : Filter I).productSetoid (fun _ => A))
      (a := fun i => p i (funMap f x)) (b := fun i => funMap f (p i ∘ x))
      (show ∀ᶠ i in U, p i (funMap f x) = funMap f (p i ∘ x) from hp (.fn f x))).trans
      (Ultraproduct.funMap_cast (u := U) (M := fun _ => A) f (fun j i => p i (x j))).symm
  · intro n r x
    refine (relMap_quotient_mk' ((U : Filter I).productSetoid (fun _ => A)) r
      (fun j i => p i (x j))).trans ?_
    exact (eventually_congr (show ∀ᶠ i in U, RelMap r (p i ∘ x) ↔ RelMap r x from
      hp (.rel r x))).trans eventually_const

/-- JEP in an elementary extension of the base from separate finite diagrams. -/
theorem joint (L : Language.{u,u}) (A : Type u) [L.Structure A] [Nonempty A]
    (B : I → Type u) [∀ i, L.Structure (B i)]
    (finite : ∀ i (s : Finset (Test L (B i))), ∃ p : B i → A, ∀ t ∈ s, Holds p t) :
    let U := fine (Finset (Σ i, Test L (B i)))
    Nonempty (A ↪ₑ[L] Power U A) ∧ Nonempty (∀ i, B i ↪[L] Power U A) := by
  classical
  choose p hp using finite
  refine ⟨⟨diag L A _⟩,⟨fun i => ?_⟩⟩
  let D := Σ i, Test L (B i)
  let part (s : Finset D) := s.preimage (Sigma.mk i) (by
    intro a _ b _ eq
    exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
  refine Classical.choose (eventual_embedding (L := L) (fine (Finset D))
    (fun s => p i (part s)) ?_)
  intro t
  exact (above ({⟨i,t⟩} : Finset D)).mono fun s hs =>
    hp _ _ t (Finset.mem_preimage.mpr (hs (Finset.mem_singleton_self _)))

/-- A finite diagram retraction over the common part is enough for
strong amalgamation. The other leg is elementary. -/
theorem strong [Nonempty C] (left : A → B) (right : A ↪[L] C)
    (ec : ∀ s : Finset (Test L B), ∃ p : B → A,
      (∀ a, p (left a) = a) ∧ ∀ t ∈ s, Holds p t) :
    let U := fine (Finset (Test L B))
    ∃ (e : B ↪[L] Power U C) (g : C ↪ₑ[L] Power U C),
      (∀ a, e (left a) = g (right a)) ∧
      ∀ b c, e b = g c → ∃ a, left a = b ∧ right a = c := by
  classical
  choose p fix hp using ec
  let U := fine (Finset (Test L B))
  obtain ⟨e,he⟩ := eventual_embedding (L := L) U (fun s => right ∘ p s) (by
    intro t
    apply (above ({t} : Finset (Test L B))).mono
    intro s hs
    have h := hp s t (hs (Finset.mem_singleton_self _))
    cases t with
    | eq x y => exact right.injective.eq_iff.trans h
    | fn f x => exact (congrArg right h).trans (right.map_fun f _)
    | rel r x => exact (right.map_rel r _).trans h)
  let g := diag L C U
  have comp (a : A) : e (left a) = g (right a) := by
    rw [he]
    exact Quotient.sound (Eventually.of_forall (fun s => congrArg right (fix s a)))
  refine ⟨e,g,comp,?_⟩
  intro b c eq
  rw [he] at eq
  obtain ⟨s,sc⟩ := (show ∀ᶠ s in U, right (p s b) = c from Quotient.exact eq).exists
  exact ⟨p s b,e.injective ((comp _).trans ((congrArg g sc).trans
    (eq.symm.trans (he b).symm))),sc⟩
end ClusterH
