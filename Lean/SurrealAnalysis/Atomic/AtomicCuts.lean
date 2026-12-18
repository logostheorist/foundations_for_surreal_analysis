import SurrealAnalysis.Exponential.PositiveMaps

/-! The two canonical equations of Berarducci–Mantova, §5. The reciprocal
in the right hand options is expressed by its defining product. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}

/-- Only the indicated positive arguments of logarithm are evaluated. -/
structure Analytic (e l : Surreal.{u} → Surreal.{u}) : Prop where
  exp : ∀ a, Preserves e (eps a)
  log : ∀ a x, 0 < x → length x < eps a → length (l x) < eps a
  field : ∀ a : Ordinal.{u}, FieldBounds (eps a)

def InfiniteLogs (f l : Surreal.{u} → Surreal.{u}) :=
  ∀ x n, 0 < l^[n] (f x)

def kSides (e l f : Surreal.{u} → Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨Set.range (fun n : ℕ => e^[n] 0) ∪
    {z | ∃ y ∈ A.L, ∃ n : ℕ, z = e^[n] (f y)},
    {z | ∃ y ∈ A.R, ∃ n : ℕ, z = l^[n] (f y)}⟩

/-- h+1 and k+1 range independently through the positive integers.
No input option is needed for the separate constant family. -/
def lSides (e l f : Surreal.{u} → Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨Set.range (fun k : ℕ => low (k+1)) ∪
    {z | ∃ y ∈ A.L, ∃ h k : ℕ, z = e^[h+1] (low (k+1) * l^[h+1] (f y))},
    {z | ∃ y ∈ A.R, ∃ h k : ℕ, ∃ v : Surreal.{u},
      v * low (k+1) = l^[h+1] (f y) ∧ z = e^[h+1] v}⟩

def KCut (e l f : Surreal.{u} → Surreal.{u}) := ∀ x, Presents (kSides e l f (canonical x)) (f x)
def LCut (e l f : Surreal.{u} → Surreal.{u}) := ∀ x, Presents (lSides e l f (canonical x)) (f x)

theorem denominator (k : ℕ) : 0 < low.{u} (k+1) := by
  rw [← low_zero]
  exact toSurreal.strictMono (by exact_mod_cast Nat.succ_pos k)

theorem exp_iter (a : Analytic e l) (i : Ordinal.{u}) (n : ℕ) :
    Preserves (e^[n]) (eps i) := by
  intro x h
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact a.exp i _ ih

theorem log_iter (a : Analytic e l) (p : InfiniteLogs f l) (i : Ordinal.{u})
    (x : Surreal.{u}) (s : length (f x) < eps i) (n : ℕ) :
    length (l^[n] (f x)) < eps i := by
  induction n with
  | zero => exact s
  | succ n ih => rw [Function.iterate_succ_apply']; exact a.log i _ (p x n) ih

def Budget (f : Surreal.{u} → Surreal.{u}) :=
  ∀ x i, (∀ y, Prior y x → length (f y) < eps i) → length (f x) ≤ eps i

theorem k_budget (a : Analytic e l) (p : InfiniteLogs f l) (c : KCut e l f) :
    Budget f := by
  intro x i ih
  apply cut_bound (c x)
  · rintro _ (⟨n,rfl⟩|⟨y,hy,n,rfl⟩)
    · exact exp_iter a i n _ (length_zero.trans_lt (phi_pos zero_lt_one _))
    · exact exp_iter a i n _ (ih y hy.1)
  · rintro _ ⟨y,hy,n,rfl⟩
    exact log_iter a p i y (ih y hy.1) n

theorem l_budget (a : Analytic e l) (p : InfiniteLogs f l) (c : LCut e l f) :
    Budget f := by
  intro x i ih
  apply cut_bound (c x)
  · rintro _ (⟨k,rfl⟩|⟨y,hy,h,k,rfl⟩)
    · exact low_short _ _
    · exact exp_iter a i _ _ ((a.field i).mul (low_short _ _)
        (log_iter a p i y (ih y hy.1) _))
  · rintro _ ⟨y,hy,h,k,v,hv,rfl⟩
    exact exp_iter a i _ _ ((a.field i).div (log_iter a p i y (ih y hy.1) _)
      (low_short _ _) (denominator k).ne' hv)

/-- Surreal.{u}n-strict at the new cut, strict at each recursive call. -/
theorem pointwise (b : Budget f) (x : Surreal.{u}) : length (f x) ≤ eps (length x) := by
  have step (i : Ordinal.{u}) : ∀ y, length y = i → length (f y) ≤ eps i := by
    induction i using Ordinal.induction with
    | h i ih =>
      intro y eq
      apply b
      intro t ht
      have lt := (prior_shorter ht).trans_eq eq
      exact (ih _ lt t rfl).trans_lt ((phi_normal 1).strictMono lt)
  exact step _ x rfl

theorem zeta_closed (b : Budget f) (γ : Ordinal.{u}) : Preserves f (zeta γ) :=
  fun x hx => (pointwise b x).trans_lt (((phi_normal 1).strictMono hx).trans_eq
    (phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) γ))

/-- At any ordinal input the canonical right side is empty. -/
theorem no_right (a : Ordinal.{u}) (y : Surreal.{u}) (h : y ∈ (canonical (ord a)).R) : False := by
  have hy := prior_shorter h.1
  rw [length_ordinal] at hy
  exact h.2.not_le ((le_length _).trans (toSurreal.monotone hy.le))

theorem ordinal_value {A : Sides.{u}} {x : Surreal.{u}} (c : Presents A x)
    (r : ∀ y ∈ A.R, False) : x = ord (length x) := by
  have p : Presents A (ord (length x)) :=
    ⟨⟨fun y hy => (c.1.1 y hy).trans_le (le_length x),fun y hy => (r y hy).elim⟩,
      fun z hz => (length_ordinal _).trans_le (c.2 z hz)⟩
  exact unique_value c p

def OnOrd (f : Surreal.{u} → Surreal.{u}) := ∀ a, f (ord a) = ord (length (f (ord a)))

theorem k_ordinal (c : KCut e l f) : OnOrd f := by
  intro a
  apply ordinal_value (c _)
  rintro _ ⟨y,hy,_⟩
  exact no_right a y hy

theorem l_ordinal (c : LCut e l f) : OnOrd f := by
  intro a
  apply ordinal_value (c _)
  rintro _ ⟨y,hy,_⟩
  exact no_right a y hy

end Dissertation.LogAtomic
