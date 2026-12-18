import SurrealAnalysis.Exponential.LeaderGraph
import SurrealAnalysis.Exponential.ExponentialOptions

/-! B085. W is the existing omega map. The facts needed about E and g
are explicit premises, including the two particular values of g. -/
noncomputable section
universe u
namespace Dissertation.ExpDiagram
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview
open Dissertation.LeaderGraph
local notation "W" => omegaMap
variable {E g : Surreal.{u} → Surreal.{u}} {x : Surreal.{u}}

theorem increasing : StrictMono omegaMap.{u} := by
  intro a b h
  obtain ⟨e,rfl⟩ := onto a
  obtain ⟨f,rfl⟩ := onto b
  rw [scale_value,scale_value]
  exact power_lt.mp h

theorem unit : W (0 : Surreal.{u}) = 1 := by
  have pos : 0 < W (0 : Surreal.{u}) := (onto 0).choose.pos
  have prod (x y : Surreal.{u}) : W (x+y) = W x * W y := by
    obtain ⟨e,rfl⟩ := onto x
    obtain ⟨f,rfl⟩ := onto y
    rw [← power_add,scale_value,scale_value,scale_value]
    rfl
  apply mul_left_cancel₀ pos.ne'
  rw [← prod,add_zero,mul_one]

theorem infinite (p : 0 < x) (n : ℕ) : (n : Surreal) < W x := by
  by_contra! h
  apply scale_order p
  have hp : 0 < W x := (onto x).choose.pos
  exact ⟨n,by rw [unit,abs_one,mul_one,abs_of_pos hp]; exact h⟩

theorem nonpositive (m : StrictMono E) (fin : ∃ n : ℕ, E 1 < n)
    (h : x ≤ 0) : E (W x) < W (W x) := by
  obtain ⟨n,hn⟩ := fin
  have w := (increasing.monotone h).trans_eq unit
  exact (m.monotone w).trans_lt (hn.trans (infinite (x := W x) (onto x).choose.pos n))

def Relation (E g : Surreal.{u} → Surreal.{u}) :=
  ∀ a, 0 < a → E (W a) = W (W (g a))

theorem exact_domain (m : StrictMono E) (fin : ∃ n : ℕ, E 1 < n)
    (r : Relation E g) (x : Surreal.{u}) :
    E (W x) = W (W x) ↔ 0 < x ∧ g x = x := by
  constructor
  · intro eq
    have p : 0 < x := lt_of_not_ge (fun h => (nonpositive m fin h).ne eq)
    exact ⟨p,increasing.injective (increasing.injective ((r x p).symm.trans eq))⟩
  · rintro ⟨p,f⟩
    rw [r x p,f]

theorem specials (r : Relation E g) (a : g 1 = 1) (b : g (W (-1)) = 0) :
    E (W 1) = W (W 1) ∧ E (W (W (-1))) = W 1 := by
  have p : 0 < W (-1 : Surreal.{u}) := (onto _).choose.pos
  rw [r 1 zero_lt_one,a,r _ p,b,unit]
  exact ⟨rfl,rfl⟩

theorem interval (r : Relation E g) {a : Surreal.{u}}
    (fixedOn : ∀ t, 1 ≤ t → t ≤ a → g t = t)
    (lo : 1 ≤ x) (hi : x ≤ a) : E (W x) = W (W x) := by
  rw [r x (zero_lt_one.trans_le lo), fixedOn x lo hi]

end Dissertation.ExpDiagram
