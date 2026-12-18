import SurrealAnalysis.Exponential.P2ExpOrdinal

/-! Definition 72 in the field, including degree zero and both strict
guards. Identify the raw sets before taking their simplest separator. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.SurdReview Dissertation.SurdReview.Genetic
open Dissertation.GuardComparison Dissertation.ExpOptions
open scoped Dissertation.Phase2.Cuesta
open Syntax

def T (x : Surreal.{u}) (n : ℕ) := ∑ i ∈ Finset.range (n+1), x^i / (i.factorial : Surreal.{u})

def original (E : Surreal.{u} → Surreal.{u}) (x : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | (z = 0 ∨ ∃ v ∈ A.L, ∃ n, z = E v * T (x-v) n) ∨
      ∃ w ∈ A.R, ∃ n, 0 < T (x-w) (2*n+1) ∧ z = E w * T (x-w) (2*n+1)},
   {z | (∃ w ∈ A.R, ∃ n, z = E w / T (w-x) n) ∨
      ∃ v ∈ A.L, ∃ n, 0 < T (v-x) (2*n+1) ∧ z = E v / T (v-x) (2*n+1)}⟩

theorem clear (x : Surreal.{u}) (n : ℕ) : T x n * F n = P x n := taylor x n

theorem positive_iff (x : Surreal.{u}) (n : ℕ) : 0 < T x n ↔ 0 < P x n := by
  rw [← clear,mul_pos_iff_of_pos_right (F_pos n)]

theorem at_least_one {x : Surreal.{u}} (p : 0 ≤ x) (n : ℕ) : 1 ≤ T x n := by
  rw [← mul_le_mul_right (F_pos n),one_mul,clear]
  exact even_or_odd p n

private theorem product (z a x : Surreal.{u}) (n : ℕ) :
    z = a * T x n ↔ z * F n = a * P x n := by
  rw [← clear,← mul_assoc,mul_left_inj' (F_pos _).ne']

private theorem ratio (z a x : Surreal.{u}) (n : ℕ) (p : 0 < T x n) :
    z = a / T x n ↔ z * P x n = a * F n := by
  rw [eq_div_iff p.ne',← clear,← mul_assoc,mul_left_inj' (F_pos _).ne']

theorem original_eq (E : Surreal.{u} → Surreal.{u}) {x : Surreal.{u}} {A : Sides.{u}}
    (p : Presents A x) :
    original E x A = guarded (lowerFamily E x A false) (upperOdd E x A) := by
  unfold original guarded
  congr 1
  · ext z
    simp only [lowerFamily,common,Set.mem_union,Set.mem_setOf_eq,product,positive_iff,
      Bool.false_eq_true,if_false]
  ext z
  have right (w) (m : w ∈ A.R) (n : ℕ) :=
    zero_lt_one.trans_le (at_least_one (sub_nonneg.mpr (p.1.2 w m).le) n)
  constructor
  · rintro (⟨w,m,n,e⟩|⟨v,m,n,h,e⟩)
    · exact .inl ⟨w,m,n,(ratio _ _ _ _ (right w m n)).mp e⟩
    exact .inr ⟨_,_,⟨v,m,n,rfl,rfl⟩,(positive_iff _ _).mp h,(ratio _ _ _ _ h).mp e⟩
  rintro (⟨w,m,n,e⟩|⟨_,_,⟨v,m,n,rfl,rfl⟩,h,e⟩)
  · exact .inl ⟨w,m,n,(ratio _ _ _ _ (right w m n)).mpr e⟩
  have q := (positive_iff _ _).mpr h
  exact .inr ⟨v,m,n,q,(ratio _ _ _ _ q).mpr e⟩

def UniformCut (E : Surreal.{u} → Surreal.{u}) :=
  ∀ (x : Surreal.{u}) (A : Sides.{u}), Presents A x → Small.{u} A.L → Small.{u} A.R →
    Presents (original E x A) (E x)

theorem guarded_iff {E : Surreal.{u} → Surreal.{u}} : UniformCut E ↔ GuardedCut E := by
  constructor
  · intro h x A p l r
    rw [← original_eq E p]
    exact h _ _ p l r
  intro h x A p l r
  rw [original_eq E p]
  exact h _ _ p l r

theorem entire {E : Surreal.{u} → Surreal.{u}} (h : UniformCut E) :
    (∀ x, 0 < E x) ∧ StrictMono E ∧ Generated (liftOne E) ∧
    liftOne E = construct stock rule ∧ Eval.Uniform (rule.eval stock (liftOne E)) (liftOne E) := by
  have k := guarded_iff.mp h
  exact ⟨positive k,strict k,direct_admission k⟩

end Dissertation.Phase2.Compounds.Exponential
