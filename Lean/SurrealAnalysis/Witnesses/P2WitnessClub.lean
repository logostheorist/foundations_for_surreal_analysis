import SurrealAnalysis.Witnesses.P2WitnessStructures
import Mathlib.SetTheory.Cardinal.Cofinality

/-! Addendum 10, Proposition L. Closure points of a monotone function
on a strict ordinal interval. The countable construction also allows
a prescribed normal map taking the interval into itself. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Witness
open Ordinal
variable {U T : Ordinal.{u}} {F G : Ordinal.{u} → Ordinal.{u}}

def Club (U : Ordinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  (∀ T ∈ C, T < U ∧ IsLimit T) ∧
  (∀ s < U, ∃ T ∈ C, s < T) ∧
  (∀ T < U, 0 < T → (∀ s < T, ∃ t ∈ C, s < t ∧ t < T) → T ∈ C)

def points (U : Ordinal.{u}) (F : Ordinal.{u} → Ordinal.{u}) : Set Ordinal.{u} :=
  {T | T < U ∧ IsLimit T ∧ ∀ t < T, F t ≤ T}

def sequence (F : Ordinal.{u} → Ordinal.{u}) (s : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => s
  | n+1 => max (Order.succ (sequence F s n)) (F (sequence F s n))

theorem closure_points (cf : Cardinal.aleph0 < U.cof) (m : Monotone F)
    (localBound : ∀ t < U, F t < U) : Club U (points U F) := by
  refine ⟨fun _ h => ⟨h.1,h.2.1⟩,?_,?_⟩
  · intro s hs
    let a := sequence F s
    have hu (n : ℕ) : a n < U := by
      induction n with
      | zero => exact hs
      | succ n ih =>
        exact max_lt ((aleph0_le_cof.mp cf.le).succ_lt ih) (localBound _ ih)
    have step (n : ℕ) : a n < a (n+1) := (Order.lt_succ _).trans_le (le_max_left _ _)
    have ht (n : ℕ) : a n < iSup a := (step n).trans_le (Ordinal.le_iSup a _)
    have below (t : Ordinal) (p : t < iSup a) : ∃ n, t < a n := by
      by_contra! q
      exact p.not_le (Ordinal.iSup_le q)
    refine ⟨iSup a,⟨iSup_lt_ord_lift (by simpa using cf) hu,⟨?_,?_⟩,?_⟩,ht 0⟩
    · exact (lt_of_le_of_lt (Ordinal.zero_le _) (ht 0)).ne'
    · intro t p
      obtain ⟨n,hn⟩ := below t p
      exact (Order.succ_le_iff.mpr hn).trans_lt (ht n)
    · intro t p
      obtain ⟨n,hn⟩ := below t p
      exact (m hn.le).trans ((le_max_right _ _).trans (ht (n+1)).le)
  · intro T u p h
    refine ⟨u,⟨p.ne',?_⟩,?_⟩
    · intro s hs
      obtain ⟨t,_,l,k⟩ := h s hs
      exact (Order.succ_le_iff.mpr l).trans_lt k
    · intro s hs
      obtain ⟨t,a,l,k⟩ := h s hs
      exact (a.2.2 _ l).trans k.le

theorem normal_points (cf : Cardinal.aleph0 < U.cof) (m : Monotone F)
    (localBound : ∀ t < U, F t < U) (n : IsNormal G) (g : ∀ t < U, G t < U) :
    ∃ C, Club U C ∧ ∀ T ∈ C, T ∈ points U F ∧ G T = T := by
  refine ⟨points U (fun t => max (F t) (G t)),
    closure_points cf (m.max n.monotone) (fun t h => max_lt (localBound t h) (g t h)),?_⟩
  intro T h
  exact ⟨⟨h.1,h.2.1,fun t l => (le_max_left _ _).trans (h.2.2 t l)⟩,
    le_antisymm ((n.2 T h.2.1 T).mpr fun t l => (le_max_right _ _).trans (h.2.2 t l))
      n.le_apply⟩

end Dissertation.Phase2.Witness
