import Mathlib.SetTheory.Surreal.Dyadic
import Mathlib.SetTheory.Ordinal.NaturalOps

/-! The finite bisection model in the open unit interval. A word w
codes the signs +- followed by w. The empty suffix gives 1/2.
At each step false chooses the lower half and true the upper half.
This gives the binary convention of Gonshor, Theorem 4.2. -/
noncomputable section
namespace Dissertation.B045.Dyadic
universe u


def value : List Bool → Surreal.{u}
  | [] => Surreal.powHalf 1
  | b :: w => Surreal.powHalf 1 * ((if b then 1 else 0) + value w)

theorem start : 2 * value.{u} [] = 1 :=
  Surreal.double_powHalf_succ_eq_powHalf 0

theorem step (b : Bool) (w : List Bool) :
    2 * value.{u} (b::w) = (if b then 1 else 0) + value w := by
  rw [value, ← mul_assoc, Surreal.double_powHalf_succ_eq_powHalf 0,
      Surreal.powHalf_zero, one_mul]

theorem inside (w : List Bool) : 0 < value.{u} w ∧ value.{u} w < 1 := by
  induction w with
  | nil => constructor <;> linarith only [start.{u}]
  | cons b w ih =>
    have h := step.{u} b w
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      constructor <;> linarith only [ih.1,ih.2,h]

theorem lower (w : List Bool) : value.{u} (false::w) < value [] := by
  have h := step.{u} false w
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  linarith only [start.{u},(inside.{u} w).2,h]

theorem upper (w : List Bool) : value.{u} [] < value (true::w) := by
  have h := step.{u} true w
  simp only [↓reduceIte] at h
  linarith only [start.{u},(inside.{u} w).1,h]

theorem unique : Function.Injective value.{u} := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons t b =>
      cases t
      · exact ((lower b).ne h.symm).elim
      · exact ((upper b).ne h).elim
  | cons t a ih =>
    cases b with
    | nil =>
      cases t
      · exact ((lower a).ne h).elim
      · exact ((upper a).ne h.symm).elim
    | cons s b =>
      have ht : t = s := by
        cases t <;> cases s
        · rfl
        · exact (((lower a).trans (upper b)).ne h).elim
        · exact (((lower b).trans (upper a)).ne h.symm).elim
        · rfl
      subst s
      have v := step t a
      rw [h, step] at v
      rw [ih (add_left_cancel v.symm)]

/-- Every new plus run starts a pair after the initial +-. -/
def rises : Bool → List Bool → ℕ
  | _, [] => 0
  | prev, b :: w => (if !prev && b then 1 else 0) + rises b w

def pairs (w : List Bool) := 1 + rises false w

def A : ℕ → List Bool
  | 0 => [false,true,true,true]
  | n+1 => [false,true,true,true,true,false] ++ A n

def B : ℕ → List Bool
  | 0 => [false,false,true]
  | n+1 => [false,false,true,true,false,false] ++ B n

def C : ℕ → List Bool
  | 0 => [true,false,true,false]
  | n+1 => [true,false,true,false,true,false] ++ C n

theorem count (n : ℕ) :
    pairs (A n) = n+2 ∧ pairs (B n) = n+2 ∧ pairs (C n) = 3*(n+1) := by
  unfold pairs
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [A,B,C,List.append,rises,Bool.not_false,
      Bool.not_true,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    omega

theorem scale (w : List Bool) (b c d e f g : Bool) :
    64 * value.{u} (b::c::d::e::f::g::w) = (if b then 32 else 0) +
      (if c then 16 else 0) + (if d then 8 else 0) + (if e then 4 else 0) +
      (if f then 2 else 0) + (if g then 1 else 0) + value w := by
  have aux (b : Bool) (k : Surreal.{u}) : (if b then k else 0) = k * (if b then 1 else 0) := by
    cases b <;> simp
  rw [aux b 32,aux c 16,aux d 8,aux e 4,aux f 2]
  linarith only [step.{u} b (c::d::e::f::g::w), step.{u} c (d::e::f::g::w),
    step.{u} d (e::f::g::w), step.{u} e (f::g::w), step.{u} f (g::w), step.{u} g w]

theorem sum (n : ℕ) : value.{u} (A n) + value (B n) = value (C n) := by
  induction n with
  | zero =>
    simp only [A,B,C]
    have h := start.{u}
    have h1 := step.{u} true []
    have h2 := step.{u} false []
    have h3 := step.{u} true [true]
    have h4 := step.{u} false [true]
    have h5 := step.{u} true [false]
    have h6 := step.{u} true [true,true]
    have h7 := step.{u} false [false,true]
    have h8 := step.{u} false [true,false]
    have h9 := step.{u} false [true,true,true]
    have h10 := step.{u} true [false,true,false]
    simp only [↓reduceIte,Bool.false_eq_true] at *
    linarith
  | succ n ih =>
    have ha := scale.{u} (A n) false true true true true false
    have hb := scale.{u} (B n) false false true true false false
    have hc := scale.{u} (C n) true false true false true false
    simp only [A,B,C,List.append,↓reduceIte,Bool.false_eq_true] at *
    change value (false::true::true::true::true::false::A n) +
      value (false::false::true::true::false::false::B n) =
      value (true::false::true::false::true::false::C n)
    linarith

def D := Set.range value.{u}

def pairCount (x : D.{u}) := pairs (Classical.choose x.property)

theorem compute (w : List Bool) :
    pairCount.{u} ⟨value w,w,rfl⟩ = pairs w := by
  unfold pairCount
  exact congrArg pairs (unique (Classical.choose_spec (show value.{u} w ∈ D from ⟨w,rfl⟩)))

theorem failure (k : ℕ) :
    ∃ a b c : D.{u}, a.val + b.val = c.val ∧
      pairCount a + pairCount b + k < pairCount c := by
  let n := k+2
  refine ⟨⟨_,A n,rfl⟩,⟨_,B n,rfl⟩,⟨_,C n,rfl⟩,sum n,?_⟩
  rw [compute,compute,compute,(count n).1,(count n).2.1,(count n).2.2]
  omega

open Ordinal
open scoped NaturalOps

def Bound (xi : Ordinal.{u}) : Prop :=
  ∀ a b c : D.{u}, a.val + b.val = c.val →
    (pairCount c : Ordinal.{u}) ≤ ((pairCount a : Ordinal.{u}) ♯ pairCount b) ♯ xi

/-- Least correction on the open unit dyadics when the sum also lies there. -/
theorem least : IsLeast {xi : Ordinal.{u} | Bound xi} omega0 := by
  constructor
  · intro a b c _
    exact (nat_lt_omega0 (pairCount c)).le.trans
      ((Ordinal.le_add_left _ _).trans (add_le_nadd _ _))
  · intro xi h
    by_contra! hs
    obtain ⟨n,rfl⟩ := lt_omega0.mp hs
    obtain ⟨a,b,c,hsum,hbad⟩ := failure.{u} n
    have hle := (show Bound _ from h) a b c hsum
    rw [nadd_nat,nadd_nat,← Nat.cast_add,← Nat.cast_add] at hle
    exact (not_le_of_gt hbad) (by exact_mod_cast hle)

/-- Any extension that agrees on these finite words inherits the obstruction. -/
theorem lower_bound (p : Surreal.{u} → Ordinal.{u})
    (agree : ∀ a : D.{u}, p a.val = pairCount a) {xi : Ordinal.{u}}
    (h : ∀ a b, p (a+b) ≤ (p a ♯ p b) ♯ xi) : omega0 ≤ xi := by
  apply least.2
  intro a b c he
  rw [← agree,← agree,← agree,← he]
  exact h _ _

end Dissertation.B045.Dyadic
