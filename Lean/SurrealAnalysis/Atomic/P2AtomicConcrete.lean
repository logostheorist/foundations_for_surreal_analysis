import SurrealAnalysis.Atomic.P2SignAtomicClasses
import SurrealAnalysis.Exponential.P2ExpOnto

/-! §6.6, Propositions 27 and 28 for the recursive exponential.
The quadratic Taylor bound suffices. No multiplicativity, monomial
formula, invariant height or choice of class representatives is needed. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Atomic.Concrete
open Dissertation.Inverse (low)
open Compounds.Exponential Cuesta Dissertation.B045
open scoped Dissertation.Phase2.Cuesta
local notation "E" => candidate
local notation "L" => logValue
variable {x y z : Surreal.{u}}

theorem real_bound (r : ℝ) : ∃ n : ℕ, real.{u} r ≤ low n := by
  obtain ⟨n,t⟩ := exists_nat_gt r
  exact ⟨n,by rw [low_nat,← map_natCast real]; exact (real_strict t).le⟩

theorem finite (n : ℕ) : ∃ m, candidate.{u}^[n] 0 ≤ low m := by
  have h : candidate.{u}^[n] 0 = real (Real.exp^[n] 0) := by
    induction n with
    | zero => exact (map_zero real).symm
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,on_real]
  rw [h]
  exact real_bound _

theorem tangent_le (x : Surreal.{u}) : x + 1 ≤ E x := by
  by_cases a : x = 0
  · rw [a,at_zero,zero_add]
  have b := tangent (Ne.symm a)
  rw [at_zero,one_mul,sub_zero,add_comm] at b
  exact b.le

theorem cofinal (m : ℕ) : low.{u} m ≤ E^[m] 0 := by
  rw [low_nat]
  induction m with
  | zero => exact (Nat.cast_zero).le
  | succ m ih =>
    rw [Nat.cast_succ,Function.iterate_succ_apply']
    exact (add_le_add_right ih 1).trans (tangent_le _)

theorem pair (add : ∀ a b : Surreal.{u}, E (a+b) = E a * E b) : Pair candidate.{u} L :=
  ⟨⟨exponential.1,log_exp,fun _ p => exp_log onto p⟩,exponential.2.1,add,finite,
    fun m => ⟨m,cofinal m⟩⟩

theorem down (p : Large x) (n : ℕ) : Large (L^[n] x) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro m
    apply exponential.2.1.lt_iff_lt.mp
    rw [exp_log onto ih.pos,low_nat,← map_natCast real,on_real]
    obtain ⟨k,b⟩ := real_bound.{u} (Real.exp m)
    exact b.trans_lt (ih k)

theorem cancel (p : Large x) (n : ℕ) : E^[n] (L^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' L,Function.iterate_succ_apply,exp_log onto (down p n).pos,ih]

theorem high (x : Surreal.{u}) : StrictMono (fun n : ℕ => E^[n] x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact (lt_add_one _).trans_le (tangent_le _)

def reach (x y : Surreal.{u}) := ∃ n : ℕ, x ≤ E^[n] y

theorem chain (a : reach x y) (b : reach y z) : reach x z := by
  obtain ⟨m,t⟩ := a
  obtain ⟨n,v⟩ := b
  exact ⟨m+n,by rw [Function.iterate_add_apply]; exact t.trans ((exponential.2.1.iterate m).monotone v)⟩

theorem common (q : Large y) (a : reach x y) (b : reach y x) :
    ∃ n : ℕ, L^[n] y ≤ x ∧ x < E^[n] y := by
  obtain ⟨i,v⟩ := a
  obtain ⟨j,w⟩ := b
  refine ⟨max i j + 1,?_,v.trans_lt (high y (Nat.lt_succ_of_le (le_max_left _ _)))⟩
  apply (exponential.2.1.iterate _).le_iff_le.mp
  rw [cancel q]
  exact w.trans ((high x).monotone ((le_max_right i j).trans (Nat.le_succ _)))

theorem mutual_iff (q : Large y) : ExpLog E L x y ↔ reach x y ∧ reach y x := by
  constructor
  · rintro ⟨n,r,t⟩
    exact ⟨⟨n,t⟩,⟨n,(cancel q n).symm.trans_le ((exponential.2.1.iterate n).monotone r)⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨n,r,t⟩ := common q a b
  exact ⟨n,r,t.le⟩

theorem classes : Equivalence
    (fun x y : {v : Surreal.{u} // Large v} => ExpLog E L x.val y.val) := by
  refine ⟨fun _ => ⟨0,le_rfl,le_rfl⟩,fun {a b} t =>
    (mutual_iff a.property).mpr ((mutual_iff b.property).mp t).symm,?_⟩
  intro a b c s t
  obtain ⟨v,w⟩ := (mutual_iff b.property).mp s
  obtain ⟨i,j⟩ := (mutual_iff c.property).mp t
  exact (mutual_iff c.property).mpr ⟨chain v i,chain j w⟩

theorem dominates (q : Large y) (n : ℕ) : (n : Surreal) * y < E y := by
  have m := q (2*n)
  rw [low_nat,Nat.cast_mul,Nat.cast_ofNat] at m
  have v : (n : Surreal) * y < y^2 / 2 := by
    rw [lt_div_iff₀ (by exact zero_lt_two),sq,mul_comm _ (2 : Surreal),← mul_assoc]
    exact mul_lt_mul_of_pos_right m q.pos
  have a : T y 2 = 1 + y + y^2 / 2 := by
    norm_num [T,Finset.sum_range_succ,Nat.factorial]
  have k : y^2 / 2 < T y 2 := by
    rw [a]
    exact lt_add_of_pos_left _ (add_pos zero_lt_one q.pos)
  have t := all_taylor q.pos.ne 2 (by
    rw [sub_zero]; exact (div_nonneg (sq_nonneg y) zero_le_two).trans_lt k) (.inl (sub_nonneg.mpr q.pos.le))
  rw [at_zero,one_mul,sub_zero] at t
  exact v.trans (k.trans t)

theorem from_dom (p : Large x) (q : Large y) (n : ℕ) (d : Dom (L^[n] x) (L^[n] y)) :
    x < E y := by
  obtain ⟨m,t⟩ := d
  rw [abs_of_pos (down p n).pos,abs_of_pos (down q n).pos] at t
  have a := (exponential.2.1.iterate n) (t.trans_lt (dominates (down q n) m))
  rw [cancel p,← Function.iterate_succ_apply,Function.iterate_succ_apply',cancel q] at a
  exact a

theorem level_implies (p : Large x) (q : Large y) (t : Level L x y) : ExpLog E L x y := by
  obtain ⟨n,a,b⟩ := t
  apply (mutual_iff q).mpr
  exact ⟨⟨1,(from_dom p q n a).le⟩,⟨1,(from_dom q p n b).le⟩⟩

open Dissertation.SurdReview Dissertation.B060 Dissertation.LogAtomic

theorem adjoint (q : Large y) (n : ℕ) : E^[n] x < y ↔ x < L^[n] y := by
  conv => lhs; rhs; rw [← cancel q n]
  exact (exponential.2.1.iterate n).lt_iff_lt

def orbit : Family.{u} ℕ where
  base n := E^[n] 0
  up n := E^[n]
  down n := L^[n]
  finite := finite
  cofinal m := ⟨m,cofinal m⟩
  rise n x p := p.above ((high x).monotone (Nat.zero_le n))
  fall n _ p := down p n
  mono n _ _ _ _ p := (exponential.2.1.iterate n).monotone p
  adj n _ _ _ p := adjoint p n
  init _ _ := ⟨0,le_rfl⟩
  comp i j x _ := ⟨i+j,(Function.iterate_add_apply E i j x).symm.le⟩

abbrev kappa := orbit.{u}.rep

theorem uniform {A : Sides.{u}} (p : Presents A x) :
    Presents (kSides E L kappa A) (kappa x) := orbit.uniform p

theorem initial : kappa.{u} 0 = Ordinal.toSurreal Ordinal.omega0 := orbit.initial

theorem simplest (p : Large x) :
    ∃! y, ExpLog E L (kappa y) x ∧ Dissertation.B025.Extends (kappa y) x := by
  obtain ⟨y,t⟩ := orbit.covers p
  exact ⟨y,⟨(mutual_iff p).mpr t.2,orbit.representatives.simple _ _ t⟩,
    fun _ q => orbit.unique ⟨p,(mutual_iff p).mp q.1⟩ t⟩

theorem simplicity : Dissertation.B025.Extends x y ↔
    Dissertation.B025.Extends (kappa x) (kappa y) := orbit.prefix_iff

theorem separated (t : x < y) (n : ℕ) : kappa x < L^[n] (kappa y) :=
  (adjoint (orbit.large _) n).mp (orbit.spaced t n)

theorem negative (a : Ordinal.{u}) :
    Presents (negativeSides L kappa a) (kappa (-Ordinal.toSurreal a)) :=
  negative_cut (show KCut E L kappa.{u} from orbit.good) finite (fun m => ⟨m,cofinal m⟩) _

theorem decreasing : StrictAnti (fun a : Ordinal.{u} => kappa (-Ordinal.toSurreal a)) :=
  fun _ _ p => orbit.strict (neg_lt_neg (Ordinal.toSurreal.strictMono p))

theorem coinitial (p : Large y) : ∃ a, kappa (-Ordinal.toSurreal a) < y := by
  obtain ⟨x',u⟩ := orbit.covers p
  obtain ⟨m,w⟩ := u.2.1
  have r : -Ordinal.toSurreal (Order.succ (length (-x'))) < x' :=
    neg_lt.mp ((le_length (-x')).trans_lt (Ordinal.toSurreal.strictMono (Order.lt_succ _)))
  exact ⟨_,(separated r m).trans_le ((exponential.2.1.iterate m).le_iff_le.mp
    (by rw [cancel (orbit.large x') m]; exact w))⟩

end Dissertation.Phase2.Signs.Atomic.Concrete
