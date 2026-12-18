import SurrealAnalysis.Cuts.P2CuestaConway
import SurrealAnalysis.Fields.P2CuestaField

/-! RSS Definition 12. A redundant option can make the ratio undefined.
Totalized division would retain both outputs even after the endpoint tests. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.ArctanGuard
open Dissertation.B025 Dissertation.SurdReview Cuesta
open scoped Dissertation.Phase2.Cuesta

def input : Sides.{u} := ⟨{-1,0},∅⟩

theorem valid : Presents input.{u} 1 := by
  refine ⟨⟨?_,fun _ h => False.elim h⟩,?_⟩
  · intro t ht
    simp [input] at ht
    rcases ht with rfl|rfl <;> norm_num
  intro y h
  apply first_positive.2 y
  refine ⟨?_,fun _ k => False.elim k⟩
  rintro _ rfl
  exact h.1 _ (by simp [input])

def ratio (x y : Surreal.{u}) := (x-y)/(1+x*y)

def trunc (n : ℕ) (t : Surreal.{u}) :=
  ∑ i ∈ Finset.range n, (-1 : Surreal)^i * t^(2*i+1) / (↑(2*i+1 : ℕ) : Surreal)

theorem singular : (-1 : Surreal.{u}) ∈ input.L ∧
    1 + (1 : Surreal.{u}) * (-1) = 0 ∧ |ratio (1 : Surreal.{u}) (-1)| ≤ 1 := by
  simp [input,ratio]

theorem collision {v c : Surreal.{u}} (hc : |v| ≤ c) (n : ℕ) :
    let l := v + trunc (2*n) (ratio 1 (-1))
    let r := v - trunc (2*n+1) (ratio (-1) 1)
    |l| ≤ c ∧ |r| ≤ c ∧ l = r := by
  simp [ratio,trunc,pow_succ,hc]

theorem no_separator {v c : Surreal.{u}} (hc : |v| ≤ c) (n : ℕ) {B : Sides.{u}}
    (l : v + trunc (2*n) (ratio 1 (-1)) ∈ B.L)
    (r : v - trunc (2*n+1) (ratio (-1) 1) ∈ B.R) : ¬ Separated B :=
  fun h => (h _ l _ r).ne (collision hc n).2.2

end Dissertation.Phase2.Compounds.ArctanGuard
