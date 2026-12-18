import SurrealAnalysis.Exponential.P2AtanUniform
import SurrealAnalysis.Exponential.P2LogUniform

/-! Size of evaluated banks for the two auxiliary partial rules.
The arctangent image stays inside the chosen domain. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds
open Dissertation.B025 Dissertation.SurdReview Cuesta
open scoped Dissertation.Phase2.Cuesta

theorem RootCut.small_banks (x : Surreal.{u}) (P : Sides.{u}) [Small.{u} P.L] [Small.{u} P.R] :
    Small.{u} (banks (field x P) x).L ∧ Small.{u} (banks (field x P) x).R := by
  have := small_field_terms x P
  constructor <;> exact small_subset (s := (field x P : Set Surreal)) (fun _ h => h.1)

namespace Atan
theorem small_banks (x : Surreal.{u}) (P : Sides.{u}) [Small.{u} P.L] [Small.{u} P.R] :
    Small.{u} (IntervalRule.sides D step A x P).L ∧
    Small.{u} (IntervalRule.sides D step A x P).R := by
  let U := IntervalRule.slots D P
  have : Small.{u} U := small_subset (s := P.L ∪ P.R) (Set.inter_subset_left)
  constructor
  · apply small_subset (s := Set.range fun i : U × ℕ => A i.1.val + step i.1.val x i.2)
    rintro _ ⟨y,m,n,rfl⟩
    exact ⟨(⟨y,m⟩,n),rfl⟩
  apply small_subset (s := Set.range fun i : U × ℕ => A i.1.val - step x i.1.val i.2)
  rintro _ ⟨y,m,n,rfl⟩
  exact ⟨(⟨y,m⟩,n),rfl⟩

theorem range_bound (tr : RCFTransfer.{u}) {x : Surreal.{u}} (hx : x ∈ D) :
    0 ≤ A x ∧ A x ≤ x := by
  rcases hx.1.eq_or_lt with e|p
  · rw [← e,zero tr]
    exact ⟨le_rfl,le_rfl⟩
  have l := laws (transfer tr)
  have z : (0 : Surreal.{u}) ∈ D := ⟨le_rfl,zero_le_one⟩
  have gz : IntervalRule.Good D step A 0 := IntervalRule.canonical_good l z
  have g : IntervalRule.Good D step A x := IntervalRule.canonical_good l hx
  have lo := IntervalRule.bound l z hx p.ne gz g 0
  have hi := IntervalRule.bound l hx z p.ne' g gz 0
  rw [zero tr,step,if_pos p] at lo
  rw [zero tr,step,if_neg (not_lt.mpr p.le)] at hi
  norm_num [poly,gap] at lo hi
  have h := pow_le_pow_of_le_one hx.1 hx.2 (show 1 ≤ 3 by decide)
  have k := pow_le_pow_of_le_one hx.1 hx.2 (show 3 ≤ 5 by decide)
  rw [pow_one] at h
  constructor <;> linarith [pow_pos p 3]

end Atan
end Dissertation.Phase2.Compounds
