import SurrealAnalysis.Atomic.P2SignKappa

/-! Conjugated integer dilations. Raising the logarithmic depth only
widens the allowed interval, so two different depths admit composition
at a common depth. -/

noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic
open Ordinal _root_.Order
open Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.LogAtomic
open Dissertation.B025 (Extends Separated stage_small small_value simplest canonical_interval)
open scoped Dissertation.Phase2.Cuesta
open Ranks (Unary)
local notation "ι" => Ordinal.toSurreal
variable {e l : Unary.{u}} {x y z : Surreal.{u}}

namespace Pair
variable (s : Pair e l)

theorem unit_low : low 1 = (1 : Surreal.{u}) := by rw [low_nat,Nat.cast_one]

theorem low_le (k : ℕ) : (1 : Surreal.{u}) ≤ low (k+1) := by
  rw [low_nat]
  exact_mod_cast Nat.succ_pos k

theorem scale_large (p : Large x) (k : ℕ) : Large (low (k+1) * x) :=
  p.above (le_mul_of_one_le_left p.pos.le (low_le k))

theorem divide_large (p : Large x) (k : ℕ) : Large (x / low (k+1)) := by
  intro n
  rw [lt_div_iff₀ (denominator k)]
  have t := p (n*(k+1))
  simpa only [low_nat,Nat.cast_mul] using t

def upper (e l : Unary.{u}) (n k : ℕ) (x : Surreal.{u}) :=
  e^[n] (low (k+1) * l^[n] x)

def lower (e l : Unary.{u}) (n k : ℕ) (x : Surreal.{u}) :=
  e^[n] (l^[n] x / low (k+1))

include s

theorem upper_large (p : Large x) (n k : ℕ) : Large (upper e l n k x) :=
  s.large_up (scale_large (s.large_down p n) k) n

theorem lower_large (p : Large x) (n k : ℕ) : Large (lower e l n k x) :=
  s.large_up (divide_large (s.large_down p n) k) n

theorem upper_mono (p : Large x) (q : Large y) (w : x ≤ y) (n k : ℕ) :
    upper e l n k x ≤ upper e l n k y :=
  (s.mono.iterate n).monotone (mul_le_mul_of_nonneg_left (s.down_mono p q w n) (denominator k).le)

theorem upper_adj (p : Large x) (q : Large y) (n k : ℕ) :
    upper e l n k x < y ↔ x < lower e l n k y := by
  rw [upper,lower,s.adj q n]
  conv => rhs; lhs; rw [← s.cancel_right p n]
  rw [(s.mono.iterate n).lt_iff_lt,lt_div_iff₀ (denominator k),mul_comm]

theorem upper_one (p : Large x) (n : ℕ) : upper e l n 0 x = x := by
  rw [upper,unit_low,one_mul,s.cancel_right p n]

omit s in
theorem scale_pow (p : Large x) (k : ℕ) : low (k+1) * x ≤ x^(k+1) := by
  cases k with
  | zero => rw [unit_low,one_mul,pow_one]
  | succ k =>
    have t : (1 : Surreal.{u}) ≤ x := unit_low.ge.trans (p 1).le
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_right _ p.pos.le
    exact (p _).le.trans (le_self_pow₀ t (Nat.succ_ne_zero _))

theorem upper_succ (p : Large x) (n k : ℕ) :
    upper e l n k x ≤ upper e l (n+1) k x := by
  rw [upper,upper,Function.iterate_succ_apply e,Function.iterate_succ_apply' l,
    s.exp_int,s.exp_log (s.large_down p n).pos]
  exact (s.mono.iterate n).monotone (scale_pow (s.large_down p n) k)

theorem promote (p : Large x) (k : ℕ) : Monotone (fun n => upper e l n k x) :=
  monotone_nat_of_le_succ fun n => s.upper_succ p n k

theorem combine (i j : ℕ × ℕ) (p : Large x) :
    ∃ t : ℕ × ℕ, upper e l (i.1+1) i.2 (upper e l (j.1+1) j.2 x) ≤
      upper e l (t.1+1) t.2 x := by
  let n := max i.1 j.1
  let k := i.2*j.2 + i.2 + j.2
  have a : i.1+1 ≤ n+1 := Nat.succ_le_succ (le_max_left _ _)
  have b : j.1+1 ≤ n+1 := Nat.succ_le_succ (le_max_right _ _)
  have m : low.{u} (k+1) = low (i.2+1) * low (j.2+1) := by
    rw [low_nat,low_nat,low_nat,← Nat.cast_mul]
    congr 1
    unfold k
    ring
  refine ⟨(n,k),((s.promote (s.upper_large p _ _) _ a).trans
    (s.upper_mono (s.upper_large p _ _) (s.upper_large p _ _) (s.promote p _ b) _ _)).trans ?_⟩
  change upper e l (n+1) i.2 (upper e l (n+1) j.2 x) ≤ upper e l (n+1) k x
  rw [upper,upper,upper,s.cancel_left,m,mul_assoc]

def levels : Family.{u} (ℕ × ℕ) where
  base n := low (n+1)
  up i := upper e l (i.1+1) i.2
  down i := lower e l (i.1+1) i.2
  finite n := ⟨n+1,le_rfl⟩
  cofinal m := ⟨m,by change low m ≤ low (m+1); rw [low_next]; exact (lt_add_one _).le⟩
  rise _ _ p := s.upper_large p _ _
  fall _ _ p := s.lower_large p _ _
  mono _ _ _ p q t := s.upper_mono p q t _ _
  adj _ _ _ p q := s.upper_adj p q _ _
  init _ p := ⟨(0,0),(s.upper_one p _).ge⟩
  comp i j _ p := s.combine i j p

abbrev lambda := s.levels.rep

theorem l_uniform {A : Sides.{u}} (p : Presents A x) :
    Presents (lSides e l s.lambda A) (s.lambda x) := by
  have t := s.levels.uniform p
  convert t using 1
  unfold Family.cut lSides
  congr 1
  · ext v
    constructor
    · rintro (q|⟨y,h,i,k,rfl⟩)
      · exact .inl q
      exact .inr ⟨y,h,(i,k),rfl⟩
    rintro (q|⟨y,h,⟨i,k⟩,rfl⟩)
    · exact .inl q
    exact .inr ⟨y,h,i,k,rfl⟩
  · ext v
    constructor
    · rintro ⟨y,h,i,k,z,w,rfl⟩
      rw [(eq_div_iff (denominator k).ne').mpr w]
      exact ⟨y,h,(i,k),rfl⟩
    rintro ⟨y,h,⟨i,k⟩,rfl⟩
    exact ⟨y,h,i,k,_,div_mul_cancel₀ _ (denominator k).ne',rfl⟩

theorem l_cut : LCut e l s.lambda := fun x => s.l_uniform (canonical_presents x)

theorem l_logs : InfiniteLogs s.lambda l :=
  fun _ n => (s.large_down (s.levels.large _) n).pos

theorem l_zero : s.lambda 0 = ι omega0 := s.levels.initial

end Pair
end Dissertation.Phase2.Signs.Atomic
