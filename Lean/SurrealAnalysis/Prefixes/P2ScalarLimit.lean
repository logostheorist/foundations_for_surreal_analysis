import SurrealAnalysis.Prefixes.P2ScalarGrid

/-! Positive nondyadic coefficients. Bounding each bracket on its own is
enough for the upper bound. For the lower bound one endpoint is odd. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open Signs Cuesta _root_.Order

theorem grid_lt (d : Scale.{u}) (k : ℤ) (n : ℕ) :
    length (k*d.part n) < length d.val + W d * omega0 := by
  have l (i : ℕ) : length (i*d.part n) < length d.val + W d * omega0 := by
    refine (upper_grid d n i i ?_).trans_lt ?_
    · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [cost_ord]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (nat_lt_omega0 _) (wpos d)) _
  cases k with
  | ofNat k => simpa using l k
  | negSucc k =>
    rw [show (Int.negSucc k : Surreal.{u}) = -((k+1:ℕ):Surreal.{u}) by simp,neg_mul,length_neg]
    exact l _

theorem infinite_cost (h : Single d x) (p : 0 < x) (nd : ¬dyadic (coeff x d)) :
    length x = length d.val + W d * omega0 := by
  have br (n : ℕ) : ∃ k : ℕ, k*d.part n < x ∧ x < (k+1:ℕ)*d.part n ∧
      (k*d.part n) ≼ x ∧ ((k+1:ℕ)*d.part n) ≼ x := by
    obtain ⟨k,hk⟩ := Scale.bracket nd n
    dsimp only at hk
    rw [h.term_eq] at hk
    have t : 0 < k + 1 := Int.cast_pos.mp (pos_of_mul_pos_left (p.trans hk.2.1) (d.part_pos _).le)
    lift k to ℕ using (show 0 ≤ k by omega)
    exact ⟨k,by simpa using hk⟩
  choose k hk using br
  let a := fun n => (k n:Surreal.{u}) * d.part n
  let b := fun n => ((k n+1:ℕ):Surreal.{u}) * d.part n
  have la (n) : a n < x := (hk n).1
  have lb (n) : x < b n := (hk n).2.1
  have diff (n) : b n - a n = d.part n := by
    dsimp [a,b]
    rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
  apply le_antisymm
  · apply birth_of_simplest (I := ULift.{u} ℕ) (J := ULift.{u} ℕ)
      (fun n => a n.down) (fun n => b n.down) x
    · exact fun i j => (la i.down).trans (lb j.down)
    · intro z l r
      apply h.simple
      apply confined
      intro n
      have lo : a n < z := l ⟨n⟩
      have hi : z < b n := r ⟨n⟩
      exact abs_lt.mpr ⟨by linarith only [lo,lb n,diff n],by linarith only [hi,la n,diff n]⟩
    · exact fun i => by simpa only [Int.cast_natCast] using grid_lt d (k i.down) i.down
    · exact fun i => by simpa only [Int.cast_natCast] using grid_lt d (k i.down+1:ℕ) i.down
  by_contra! t
  obtain ⟨i,hi,lt⟩ := (Ordinal.lt_add_of_limit (isLimit_mul (wpos d) isLimit_omega0)).mp t
  have u : i < W d * omega0 := hi
  obtain ⟨j,hj,jl⟩ := (Ordinal.lt_mul_of_limit isLimit_omega0).mp u
  obtain ⟨n,rfl⟩ := lt_omega0.mp hj
  have upper : length x < cost d n := (lt.trans (add_lt_add_left jl _)).trans_eq (cost_ord d n).symm
  have lower (r : ℕ) (odd : r%2 = 1) (g : r*d.part n ≼ x) : False := by
    have l := lower_grid d n r 0 (by rw [zero_mul];omega) (.inr odd)
    rw [Nat.zero_add] at l
    exact upper.not_le (l.trans g.1)
  by_cases t : k n % 2 = 1
  · exact lower _ t (hk n).2.2.1
  exact lower (k n+1) (by omega) (hk n).2.2.2

end Dissertation.Phase2.PureLengths
