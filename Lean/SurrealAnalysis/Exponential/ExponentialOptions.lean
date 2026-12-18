import SurrealAnalysis.Uniformity.Coordinates
import SurrealAnalysis.Ordinals.OmegaMap

/-! Correction 117. The quotient is specified relationally on the surreal ring.
The input presentation of Gonshor's exponential and the two exponential facts
used in the estimate below are hypotheses. No exponential is postulated. -/
noncomputable section
universe u
namespace Dissertation.ExpOptions
open Ordinal Dissertation.SurdReview
open Dissertation.B060 (length le_length length_ordinal)

theorem ceiling (x : Surreal.{u}) :
    ∃ a : Ordinal.{u}, Presents ⟨{0,x}, ∅⟩ (toSurreal a) ∧
      0 < toSurreal a ∧ x < toSurreal a := by
  let A := {a : Ordinal.{u} | 0 < toSurreal a ∧ x < toSurreal a}
  have hn : A.Nonempty := by
    refine ⟨length (max 0 x) + 1, ?_⟩
    have h := (le_length (max 0 x)).trans_lt
      (toSurreal.lt_iff_lt.mpr (Order.lt_succ _))
    exact ⟨(le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
  have ha : sInf A ∈ A := csInf_mem hn
  refine ⟨sInf A, ⟨⟨?_,fun _ h => False.elim h⟩, ?_⟩, ha⟩
  · intro l hl
    rcases Set.mem_insert_iff.mp hl with rfl|h
    · exact ha.1
    · exact (Set.mem_singleton_iff.mp h).trans_lt ha.2
  · intro z hz
    rw [length_ordinal]
    exact csInf_le' (s := A)
      ⟨(hz.1 0 (by simp)).trans_le (le_length _),
       (hz.1 x (by simp)).trans_le (le_length _)⟩

theorem upper_bound {E W g : Surreal.{u} → Surreal.{u}} (m : StrictMono E) (w : Monotone W)
    {x a : Surreal.{u}} (xa : x < a) (aw : a ≤ W a) (ga : g a ≤ a + 1)
    (rel : E (W a) = W (W (g a))) : E x < W (W (a + 1)) :=
  (m (xa.trans_le aw)).trans_le (rel.trans_le (w (w ga)))

def step (d : Surreal.{u}) : Surreal.{u} := if 0 < d then 1 else 0
def denom (d : Surreal.{u}) := step d * d + (1 - step d)
def num (p d H : Surreal.{u}) := step d * p + (1 - step d) * H

theorem published_failure :
    let old := fun d : Surreal.{u} => step d * d + step (-d)
    old (1 + (0 - 1)) = 0 ∧ old (1 + (0 - 2)) = 1 ∧
    (1 : Surreal.{u}) < 1 * (1 + (2 - 0)) := by
  norm_num [step]

theorem denominator_pos (d : Surreal.{u}) : 0 < denom d := by
  by_cases h : 0 < d <;> simp [denom, step, h]

theorem left_selector (p b : Surreal.{u}) :
    p * step b * b = if 0 < b then p*b else 0 := by
  by_cases h : 0 < b <;> simp [step,h]

theorem right_selector (p d H z : Surreal.{u}) :
    z * denom d = num p d H ↔
      (0 < d ∧ z*d = p) ∨ (d ≤ 0 ∧ z = H) := by
  rcases lt_or_ge 0 d with h|h
  · simp [denom,num,step,h,not_le_of_gt h]
  · simp [denom,num,step,h,not_lt_of_ge h]

/-- P is the set of numerator and denominator pairs from all Left slots
and odd degrees. A supplies all unchanged bounds, including Left zero. -/
def guarded (A : Sides.{u}) (P : Set (Surreal.{u} × Surreal.{u})) : Sides.{u} :=
  ⟨A.L, A.R ∪ {z | ∃ p d, (p,d) ∈ P ∧ 0 < d ∧ z*d = p}⟩

def total (A : Sides.{u}) (P : Set (Surreal.{u} × Surreal.{u})) (H : Surreal.{u}) : Sides.{u} :=
  ⟨A.L, A.R ∪ {z | ∃ p d, (p,d) ∈ P ∧ z * denom d = num p d H}⟩

theorem same_simplest {A : Sides.{u}} {P : Set (Surreal.{u} × Surreal.{u})} {e H : Surreal.{u}}
    (p : Presents (guarded A P) e) (h : e < H) :
    Presents (total A P H) e := by
  refine ⟨⟨p.1.1,?_⟩, fun y hy => p.2 y ⟨hy.1,?_⟩⟩
  · rintro z (r|⟨a,d,i,q⟩)
    · exact p.1.2 z (.inl r)
    rcases (right_selector _ _ _ _).mp q with w|⟨_,rfl⟩
    · exact p.1.2 z (.inr ⟨a,d,i,w⟩)
    · exact h
  · rintro z (r|⟨a,d,i,q⟩)
    · exact hy.2 z (.inl r)
    exact hy.2 z (.inr ⟨a,d,i,(right_selector _ _ _ _).mpr (.inl q)⟩)

end Dissertation.ExpOptions
