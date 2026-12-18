import SurrealAnalysis.Prefixes.P2PlusWeight

/-! Fact 4, items 14 to 16. The number of dyadic grid increments
is independent of the scale. At scale one it counts the signs after the first. -/
noncomputable section
universe u
namespace Dissertation.Phase2.PureLengths
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview Dissertation.B052
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre
variable {x y z t : Surreal.{u}} {d e : Scale.{u}}
open Signs Signs.Facts Cuesta _root_.Order

theorem cost_ord (d : Scale.{u}) (n : ℕ) :
    cost d n = length d.val + W d * n := by
  induction n with
  | zero => simp [cost_zero]
  | succ n ih => rw [cost_succ,ih,Nat.cast_succ,mul_add,mul_one,add_assoc]

theorem reduced_cost (d : Scale.{u}) {a n k : ℕ} (lo : a*2^n < k) (hi : k ≤ (a+1)*2^n)
    (red : n = 0 ∨ k % 2 = 1) :
    length (k*d.part n) = cost d (a+n) :=
  (upper_grid d n k a hi).antisymm (lower_grid d n k a lo red)

theorem common_cost (n k : ℕ) (p : 0 < k) :
    ∃ m : ℕ, ∀ d : Scale.{u}, length (k*d.part n) = cost d m := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    exact ⟨j,fun d => by rw [part_zero,integer_length]⟩
  | succ n ih =>
    rcases show ∃ j, k = 2*j ∨ k = 2*j+1 from ⟨k/2,by omega⟩ with ⟨j,rfl|rfl⟩
    · obtain ⟨m,hm⟩ := ih j (by omega)
      exact ⟨m,fun d => by rw [twice,hm]⟩
    have t := Nat.lt_mul_div_succ (2*j) (show 0 < 2^(n+1) by positivity)
    rw [Nat.mul_comm (2^(n+1))] at t
    exact ⟨_,fun d => reduced_cost d (Nat.lt_succ_of_le (Nat.div_mul_le_self _ _)) t (.inr (by omega))⟩

theorem unit_cost (n : ℕ) : cost unitScale.{u} n = 1 + n := by
  have t := weight_bound unitScale.{u}
  rw [unit_val,Signs.Facts.length_one] at t
  rw [cost_ord,unit_val,Signs.Facts.length_one,t.antisymm (one_le_iff_pos.mpr (wpos _)),one_mul]

theorem real_pos {r : ℝ} (p : 0 < r) : 0 < real.{u} r := by
  simpa only [map_zero] using real_strict.{u} p

theorem as_grid {r : ℝ} (p : 0 < r) (h : dyadic r) :
    ∃ n k : ℕ, 0 < k ∧ r*2^n = k := by
  obtain ⟨n,k,hk⟩ := h
  have t : 0 < k := Int.cast_pos.mp ((show 0 < r*2^n by positivity).trans_eq hk)
  lift k to ℕ using t.le
  exact ⟨n,k,by omega,by rwa [Int.cast_natCast] at hk⟩

theorem grid_eq (d : Scale.{u}) {r : ℝ} {n k : ℕ} (h : r*2^n = k) :
    d.val * real r = k*d.part n := by
  simpa only [Int.cast_natCast] using dyadic_eq_grid d (k := (k:ℤ)) (n := n) (r := r)
    (by rwa [Int.cast_natCast])

theorem dyadic_cost {r : ℝ} (p : 0 < r) (h : dyadic r) :
    ∃ m : ℕ, length (flat (real.{u} r) (real_pos p)) = m ∧
    ∀ d : Scale.{u}, length (d.val * real r) = cost d m := by
  obtain ⟨n,k,u,t⟩ := as_grid p h
  obtain ⟨m,hm⟩ := common_cost.{u} n k u
  have a (d : Scale.{u}) : length (d.val * real r) = cost d m := by rw [grid_eq d t,hm]
  have b := a unitScale
  rw [unit_val,one_mul,unit_cost] at b
  exact ⟨m,by rw [flat,length_dropFirst,b,Ordinal.add_sub_cancel],a⟩

theorem dyadic_natural (d : Scale.{u}) {r : ℝ} (p : 0 < r) (h : dyadic r) :
    length (d.val * real r) = length d.val ♯
      omega0 ^ plusCount (power d) ⨳ length (flat (real r) (real_pos p)) := by
  obtain ⟨m,l,t⟩ := dyadic_cost.{u} p h
  rw [t,l,← weight_power]
  rfl

end Dissertation.Phase2.PureLengths
