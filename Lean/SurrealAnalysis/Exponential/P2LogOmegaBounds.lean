import SurrealAnalysis.Exponential.P2LogOmegaRule

/-! Obtain the two comparison bounds from the canonical recursion.
Incomparable inputs split at a common strict prefix. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.LogOmega
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.B060 (length)
open Cuesta (omega_multiple_lt omega_pos)
open Dissertation.CutReview (om_strict)
open scoped Dissertation.Phase2.Cuesta
open Syntax

variable {a b c : Surreal.{u}} {f : Map.{u}}

theorem divisor (n : ℕ) : 0 < (n+1 : Surreal.{u}) :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem large (p : 0 < a) (m n : ℕ) : (m : Surreal) < gap a n :=
  by simpa only [Dissertation.CutReview.om_zero,one_mul] using
       omega_multiple_lt (div_pos p (divisor n)) m

theorem double_gap (p : a < b) (n : ℕ) : gap a n + gap a n < gap b n := by
  rw [← mul_two]
  simpa only [gap,Nat.cast_ofNat] using
    omega_multiple_lt (div_lt_div_of_pos_right p (divisor n)) 2

theorem sum_gap (p : a < c) (q : b < c) (n : ℕ) : gap a n + gap b n < gap c n := by
  rcases le_total a b with h|h
  · exact lt_of_le_of_lt (add_le_add_right
      (om_strict.monotone (div_le_div_of_nonneg_right h (divisor n).le)) _) (double_gap q n)
  exact lt_of_le_of_lt (add_le_add_left
    (om_strict.monotone (div_le_div_of_nonneg_right h (divisor n).le)) _) (double_gap p n)

def Bounds (f : Map.{u}) (a b : Surreal.{u}) :=
  ∀ n : ℕ, (n+1 : Surreal) < f b - f a ∧ f b - f a < gap (b-a) n

theorem direct (l : a < b) (p : Prior a b ∨ Prior b a)
    (ha : Good f a) (hb : Good f b) : Bounds f a b := by
  intro n
  rcases p with p|p
  · have m : a ∈ (canonical b).L := ⟨p,l⟩
    have i := hb.1.1 _ (.inl ⟨a,m,n,rfl⟩)
    have j := hb.1.2 _ (.inr ⟨a,m,n,rfl⟩)
    constructor <;> linarith
  have m : b ∈ (canonical a).R := ⟨p,l⟩
  have i := ha.1.1 _ (.inr ⟨b,m,n,rfl⟩)
  have j := ha.1.2 _ (.inl ⟨b,m,n,rfl⟩)
  constructor <;> linarith

theorem bounds (l : a < b) (ha : Good f a) (hb : Good f b) : Bounds f a b := by
  by_cases p : Prior a b ∨ Prior b a
  · exact direct l p ha hb
  obtain ⟨c,q,r,t|t⟩ := (Signs.lexicographic a b).mp
    ⟨l.ne,fun h => p (.inl h),fun h => p (.inr h)⟩
  · have i : c ∈ (canonical a).R := ⟨q,t.1⟩
    have j : c ∈ (canonical b).L := ⟨r,t.2⟩
    intro n
    have s := sum_gap (show c-a < b-a by exact sub_lt_sub_right t.2 _)
      (show b-c < b-a by exact sub_lt_sub_left t.1 _) n
    have v := ha.1.2 _ (.inl ⟨c,i,n,rfl⟩)
    have w := hb.1.1 _ (.inl ⟨c,j,n,rfl⟩)
    have d := ha.1.1 _ (.inr ⟨c,i,n,rfl⟩)
    have e := hb.1.2 _ (.inr ⟨c,j,n,rfl⟩)
    constructor
    · linarith only [v,w,divisor.{u} n]
    linarith only [s,d,e]
  exact False.elim (l.asymm (t.1.trans t.2))

theorem strict (l : a < b) (ha : Good f a) (hb : Good f b) : f a < f b :=
  sub_pos.mp ((divisor 0).trans ((bounds l ha hb 0).1))

/-- The upper-input estimates from Theorem 58, with the same base
and the same upper option in both powers (Correction 172). -/
theorem upper_comparison (l : a < b) (r : b ≤ c) (hb : Good f b) (hc : Good f c)
    (n : ℕ) :
    f b + (n+1 : Surreal) ≤ f c + (n+1 : Surreal) ∧
    f b - (n+1 : Surreal) ≤ f c - (n+1 : Surreal) ∧
    f c - gap (c-a) n ≤ f b - gap (b-a) n := by
  rcases r.eq_or_lt with rfl|r
  · exact ⟨le_rfl,le_rfl,le_rfl⟩
  have s := sum_gap (sub_lt_sub_left l c) (sub_lt_sub_right r a) n
  have e := (bounds r hb hc n).2
  have m := strict r hb hc
  exact ⟨by linarith,by linarith,by linarith⟩

theorem lower_comparison (l : a ≤ b) (r : b < c) (ha : Good f a) (hb : Good f b)
    (n : ℕ) :
    f a + (n+1 : Surreal) ≤ f b + (n+1 : Surreal) ∧
    f b + gap (c-b) n ≤ f a + gap (c-a) n := by
  rcases l.eq_or_lt with rfl|l
  · exact ⟨le_rfl,le_rfl⟩
  have s := sum_gap (sub_lt_sub_left l c) (sub_lt_sub_right r a) n
  have e := (bounds l ha hb n).2
  have m := strict l ha hb
  exact ⟨by linarith,by linarith⟩

end Dissertation.Phase2.Compounds.LogOmega
