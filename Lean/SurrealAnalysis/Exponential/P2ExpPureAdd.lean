import SurrealAnalysis.Exponential.P2ExpTranslate
import SurrealAnalysis.NormalForms.P2Ressayre

/-! Addition on the purely infinite subgroup by comparison with the
Conway multiplication cut, using two independent birthday inductions. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B045 Dissertation.SurdReview Dissertation.B025 Cuesta
open Dissertation.B060 (length)
open scoped Dissertation.Phase2.Cuesta

variable {x y a b : Surreal.{u}}
local notation "E" => candidate

theorem low_half (h : PurelyInfinite x) (m : a ∈ (expSides x).L) : 2*a < E x := by
  rcases m with rfl|⟨z,k,w,u,rfl⟩
  · simpa using exponential.1 x
  have p := option_iff.mp k
  exact (step_exp p.2).double (forward_gap h p) (exponential.1 _) u

theorem high_twice (h : PurelyInfinite x) (m : a ∈ (expSides x).R) : 2*E x < a := by
  obtain ⟨z,k,w,u,rfl⟩ := m
  have p := option_iff.mp k
  rw [lt_div_iff₀ u.1,mul_assoc]
  exact (step_exp p.2.symm).double (pure_gap h p) (exponential.1 _) u

theorem mixed_corner (hx : PurelyInfinite x) (hy : PurelyInfinite y)
    (i : Earlier x y) (j : Earlier y x) (m : a ∈ (expSides x).L) (n : b ∈ (expSides y).R) :
    E (x+y) < Arithmetic.corner (E x) (E y) a b := by
  have z := (left_twice hx i m).1
  have p := (exponential.1 y).trans ((canonical_good taylor_bounds y).1.2 _ n)
  have h := right_twice hy j n
  rw [add_comm y x,mul_comm b] at h
  unfold Arithmetic.corner
  linarith only [h,mul_lt_mul_of_pos_right (low_half hx m) p,
    mul_nonneg z (exponential.1 y).le]

theorem product_separates (hx : PurelyInfinite x) (hy : PurelyInfinite y)
    (i : Earlier x y) (j : Earlier y x) :
    Extends (E x * E y) (E (x+y)) := by
  apply simplest (Arithmetic.product_uniform (canonical_good taylor_bounds x)
    (canonical_good taylor_bounds y))
  constructor
  · rintro _ ⟨a,b,⟨m,n⟩|⟨m,n⟩,rfl⟩
    · obtain ⟨u,v⟩ := left_twice hx i m
      obtain ⟨w,t⟩ := left_twice hy j n
      rw [add_comm y x,mul_comm b] at t
      unfold Arithmetic.corner
      linarith only [v,t,mul_nonneg u w]
    · have l := high_twice hx m
      have r := high_twice hy n
      have pa := (exponential.1 x).trans ((canonical_good taylor_bounds x).1.2 _ m)
      have pb := (exponential.1 y).trans ((canonical_good taylor_bounds y).1.2 _ n)
      unfold Arithmetic.corner
      linarith only [mul_lt_mul_of_pos_right l pb,mul_lt_mul_of_pos_left r pa,
        exponential.1 (x+y)]
  rintro _ ⟨a,b,⟨m,n⟩|⟨m,n⟩,rfl⟩
  · exact mixed_corner hx hy i j m n
  have h := mixed_corner hy hx j i n m
  rw [add_comm y x,Arithmetic.corner,mul_comm b,mul_comm (E y),mul_comm b a,add_comm (E x * b)] at h
  exact h

open Ordinal _root_.Order in
theorem pure_addition : Truncations.ExpData.MultiplicativeOnJ candidate.{u} := by
  intro x y hx hy
  induction x using (InvImage.wf length wellFounded_lt).induction generalizing y with
  | h x ix =>
    induction y using (InvImage.wf length wellFounded_lt).induction with
    | h y iy =>
      have i : Earlier x y := fun z hz l => ix z l y hz hy
      have j : Earlier y x := by
        intro z hz l
        rw [add_comm,mul_comm]
        exact iy z l hz
      have u := sum_separates hx hy i j
      have v := product_separates hx hy i j
      by_contra ne
      exact (prior_shorter (show Prior (E (x+y)) (E x * E y) from ⟨u,ne⟩)).not_le v.1

end Dissertation.Phase2.Compounds.Exponential

namespace Dissertation.Phase2.Truncations
open Compounds.Exponential

theorem candidate_shift_add (a b : Surreal.{u}) :
    native_data.shift (a+b) = native_data.shift a + native_data.shift b :=
  native_data.shift_add pure_addition a b

theorem candidate_ell_mul {x y : Surreal.{u}} (nx : x ≠ 0) (ny : y ≠ 0) :
    native_data.ell (x*y) (mul_ne_zero nx ny) = native_data.ell x nx + native_data.ell y ny :=
  native_data.ell_mul pure_addition nx ny

theorem candidate_krull (x y : Surreal.{u}) :
    native_data.{u}.krull 0 = ⊤ ∧ native_data.{u}.krull 1 = 0 ∧
    native_data.krull (x*y) = native_data.krull x + native_data.krull y ∧
    min (native_data.krull x) (native_data.krull y) ≤ native_data.krull (x+y) :=
  native_data.krull_laws pure_addition x y

end Dissertation.Phase2.Truncations
