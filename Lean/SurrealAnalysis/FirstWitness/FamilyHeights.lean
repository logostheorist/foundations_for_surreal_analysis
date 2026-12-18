import SurrealAnalysis.AtomicHeights.AtomicTraces

/-! Uniform closure under composition on each tree. The separate least
height calculation uses bounded images of the joint evaluation. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}
open Dissertation.FirstWitnessHeight

universe v w
variable {X : Type v} {I : Type w} (b : X → Ordinal.{u}) {n : I → ℕ}
  (G : ∀ i, (Fin (n i) → X) → X)

/-- A fixed tree is preserved by every finite term exactly when
each named operation preserves it. Constants have arity zero. -/
theorem term_closure_iff (T : Ordinal.{u}) :
    preserves b G T ↔ ∀ (k : ℕ) (q : (Fin k → X) → X), Term G q →
      ∀ a, (∀ j, b (a j) < T) → b (q a) < T := by
  refine ⟨fun _h _ _ h => finite_terms b G _h h,?_⟩
  intro h i a ha
  exact h (n i) (G i) (.comp i (fun j x => x j) (fun j => .coord j)) a ha

/-- One bound suffices for every word, including the identity. -/
theorem bvr_word {fs : List (Surreal.{u} → Surreal.{u})} {m : Ordinal.{u}}
    (h : ∀ f ∈ fs, BVR f ≤ ↑m) :
    BVR (fs.foldr Function.comp id) ≤ ↑m :=
  (uniform_iff _ m).mpr fun γ =>
    preserves_word (fun f hf => (uniform_iff f m).mp (h f hf) γ)

/-- The bridge from VR to BVR is used once for the generators. -/
theorem vr_stability {fs : List (Surreal.{u} → Surreal.{u})} {M : Ordinal.{u}}
    (h : ∀ f ∈ fs, VR f ≤ ↑M) (γ : Ordinal.{u}) :
    Preserves (fs.foldr Function.comp id) (phi ((M+1)+1) γ) :=
  preserves_word fun f hf => commonCutoff_preserved (bound_of_vr_le (h f hf)) γ

/-- Theorem 60 for every finite composition. Only the two cut
budgets enter. There is no minimality or ordinal lower bound premise. -/
theorem atomic_word {k m : Surreal.{u} → Surreal.{u}}
    (bk : Budget k) (bm : Budget m) (γ : Ordinal.{u})
    (fs : List (Surreal.{u} → Surreal.{u})) (h : ∀ f ∈ fs, f = k ∨ f = m) :
    Preserves (fs.foldr Function.comp id) (zeta γ) := by
  apply preserves_word
  intro g hg
  rcases h g hg with rfl|rfl
  · exact zeta_closed bk γ
  · exact zeta_closed bm γ

def candidates (t : Ordinal.{u}) :=
  {s | t ≤ s ∧ ∀ i a, (∀ j, b (a j) < t) → b (G i a) < s}

def nextHeight (t : Ordinal.{u}) := sInf (candidates b G t)

/-- Nonemptiness represents the smallness of each joint evaluation image.
The seed is a strict cutoff. Its value can be 1 or a witness birthday plus 1. -/
theorem first_invariant (small : ∀ t, (candidates b G t).Nonempty) (seed : Ordinal.{u}) :
    IsLeast {t | seed ≤ t ∧ preserves b G t} (nfp (nextHeight b G) seed) := by
  let F := nextHeight b G
  have spec (t) : F t ∈ candidates b G t := csInf_mem (small t)
  have mono : Monotone F := by
    intro s t le
    exact csInf_le' (s := candidates b G s) ⟨le.trans (spec t).1,
      fun i a ha => (spec t).2 i a (fun j => (ha j).trans_le le)⟩
  refine ⟨⟨le_nfp F seed,?_⟩,fun t ht => nfp_le_fp mono ht.1
    (csInf_le' (s := candidates b G t) ⟨le_rfl,ht.2⟩)⟩
  intro i a ha
  choose stage hs using fun j => lt_nfp.mp (ha j)
  obtain ⟨N,hN⟩ := (Set.finite_range stage).bddAbove
  have chain : Monotone (fun m : ℕ => F^[m] seed) := by
    apply monotone_nat_of_le_succ
    intro m
    rw [Function.iterate_succ_apply']
    exact (spec _).1
  apply lt_nfp.mpr
  refine ⟨N+1,?_⟩
  rw [Function.iterate_succ_apply']
  exact (spec _).2 i a (fun j => (hs j).trans_le (chain (hN ⟨j,rfl⟩)))

theorem least_terms (small : ∀ t, (candidates b G t).Nonempty)
    (seed : Ordinal.{u}) {k : ℕ} {q : (Fin k → X) → X} (term : Term G q)
    (a : Fin k → X) (ha : ∀ j, b (a j) < nfp (nextHeight b G) seed) :
    b (q a) < nfp (nextHeight b G) seed :=
  finite_terms b G (first_invariant b G small seed).1.2 term a ha

/-- With just the maps, a witness born on a fixed point may be
retained at its successor. The field version is in AtomicTraces. -/
theorem first_maps_above {k m : Surreal.{u} → Surreal.{u}} (bk : Bounds k) (bm : Bounds m)
    (d : Ordinal.{u}) :
    IsLeast {t | d < t ∧ Preserves k t ∧ Preserves m t}
      (if eps d = d then Order.succ d else nfp eps (Order.succ d)) := by
  split
  next eq =>
    obtain ⟨i,rfl⟩ := zeta_range eq
    exact ⟨⟨Order.lt_succ _,bk.spectrum.mpr (Or.inr ⟨i,Or.inr rfl⟩),
      bm.spectrum.mpr (Or.inr ⟨i,Or.inr rfl⟩)⟩,fun _ h => Order.succ_le_of_lt h.1⟩
  next ne =>
    obtain ⟨j,hj⟩ := zeta_range ((phi_normal 1).nfp_fp (Order.succ d))
    refine ⟨⟨Order.succ_le_iff.mp (le_nfp eps _),
      bk.spectrum.mpr (Or.inr ⟨j,Or.inl hj.symm⟩),
      bm.spectrum.mpr (Or.inr ⟨j,Or.inl hj.symm⟩)⟩,?_⟩
    intro t ht
    rcases bk.spectrum.mp ht.2.1 with rfl|⟨i,rfl|rfl⟩
    · exact (ht.1.not_le (Ordinal.zero_le _)).elim
    · exact nfp_le_fp (phi_normal 1).monotone (Order.succ_le_of_lt ht.1)
        (phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i).le
    · have fix : eps (zeta i) = zeta i := phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i
      have lt : d < zeta i := (Order.lt_succ_iff.mp ht.1).lt_of_ne (fun eq => ne (eq.symm ▸ fix))
      exact (nfp_le_fp (phi_normal 1).monotone (Order.succ_le_of_lt lt) fix.le).trans
        (Order.le_succ _)
end Dissertation.LogAtomic
