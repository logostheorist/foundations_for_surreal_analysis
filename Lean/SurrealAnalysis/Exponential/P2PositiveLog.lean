import SurrealAnalysis.Exponential.P2ExpReal

/-! Theorem 2. Transfer a surjectivity input for any solution of Definition 72
to the constructed exponential. The linear Taylor bounds give two strictly
separated options per positive input option, without asserting simplicity. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B025 Dissertation.SurdReview Cuesta
open scoped Dissertation.Phase2.Cuesta

def OntoPositive (E : Map.{u}) := ∀ a, 0 < a → ∃ x, E x = a

theorem transfer (E : Map.{u}) (p : UniformCut E) (h : OntoPositive E) :
    OntoPositive candidate.{u} := by
  rwa [← exists_unique.unique p solution]

def logValue (a : Surreal.{u}) := Function.invFun candidate a

theorem log_exp (x : Surreal.{u}) : logValue (candidate x) = x :=
  Function.leftInverse_invFun exponential.2.1.injective x

theorem exp_log (h : OntoPositive candidate.{u}) {a : Surreal.{u}} (ha : 0 < a) :
    candidate (logValue a) = a := by
  obtain ⟨x,rfl⟩ := h a ha
  rw [log_exp]

theorem real_log (r : ℝ) (hr : 0 < r) :
    logValue (real.{u} r) = real (Real.log r) := by
  have e := log_exp (real.{u} (Real.log r))
  rwa [on_real,Real.exp_log hr] at e

theorem tangent {x y : Surreal.{u}} (ne : x ≠ y) :
    candidate x * (1 + (y-x)) < candidate y := by
  by_cases p : 0 < 1 + (y-x)
  · apply bounds taylor_bounds ne (canonical_good taylor_bounds _) (canonical_good taylor_bounds _)
    refine ⟨p,?_⟩
    have e : 1 + (y-x) = T (y-x) 1 := by
      simp [T,Finset.sum_range_succ]
    by_cases s : 0 ≤ y-x
    · exact ⟨1,by rw [weight,if_pos s,e]⟩
    exact ⟨0,by rw [weight,if_neg s]; exact e⟩
  exact (mul_nonpos_of_nonneg_of_nonpos (exponential.1 x).le (le_of_not_gt p)).trans_lt
    (exponential.1 y)

theorem brackets {a b : Surreal.{u}} (ha : candidate (logValue a) = a)
    (hb : candidate (logValue b) = b) (ne : a ≠ b) :
    logValue b + (1 - b/a) < logValue a ∧ logValue a < logValue b + (a/b - 1) := by
  have pa : 0 < a := (exponential.1 (logValue a)).trans_eq ha
  have pb : 0 < b := (exponential.1 (logValue b)).trans_eq hb
  have k : logValue a ≠ logValue b := fun e => ne (ha.symm.trans ((congrArg candidate e).trans hb))
  have l := tangent k
  have r := tangent (Ne.symm k)
  rw [ha,hb,mul_comm,← lt_div_iff₀ pa] at l
  rw [ha,hb,mul_comm,← lt_div_iff₀ pb] at r
  constructor <;> linarith only [l,r]

def linearSides (a : Surreal.{u}) (A : Sides.{u}) : Sides.{u} :=
  ⟨{z | ∃ b ∈ A.L ∪ A.R, 0 < b ∧ z = logValue b + (1 - b/a)},
   {z | ∃ b ∈ A.L ∪ A.R, 0 < b ∧ z = logValue b + (a/b - 1)}⟩

theorem linear_between (h : OntoPositive candidate.{u}) {a : Surreal.{u}} (ha : 0 < a)
    {A : Sides} (p : Presents A a) : Between (linearSides a A) (logValue a) := by
  have step (b) (m : b ∈ A.L ∪ A.R) (hb : 0 < b) :=
    brackets (exp_log h ha) (exp_log h hb)
      (m.elim (fun k => (p.1.1 b k).ne') (fun k => (p.1.2 b k).ne))
  constructor
  · rintro _ ⟨b,m,hb,rfl⟩
    exact (step b m hb).1
  rintro _ ⟨b,m,hb,rfl⟩
  exact (step b m hb).2

end Dissertation.Phase2.Compounds.Exponential

namespace Dissertation.Phase2.Compounds.Exponential
open Dissertation.B025 Dissertation.SurdReview Cuesta Arithmetic Signs
open scoped Dissertation.Phase2.Cuesta

theorem two_input : Presents (⟨{1},∅⟩ : Sides.{u}) 2 := by
  simpa [successorStep,one_add_one_eq_two] using successor_rule first_positive.{u}

theorem linear_failure :
    ¬ Presents (linearSides (2 : Surreal.{u}) ⟨{1},∅⟩) (logValue 2) := by
  intro p
  have o := log_exp (0 : Surreal.{u})
  rw [at_zero] at o
  have v := real_log.{u} 2 (by norm_num)
  rw [map_ofNat] at v
  rw [v] at p
  have m : Between (linearSides (2 : Surreal.{u}) ⟨{1},∅⟩) (real (3/4)) := by
    constructor <;> rintro _ ⟨b,h,_,rfl⟩ <;> simp at h <;> subst b <;>
      rw [o,map_div₀,map_ofNat,map_ofNat] <;> norm_num
  have l := p.1.1 _ ⟨1,Or.inl rfl,zero_lt_one,rfl⟩
  have r := p.1.2 _ ⟨1,Or.inl rfl,zero_lt_one,rfl⟩
  rw [o] at l r
  have near : |Real.log 2 - 3/4| < 1/2^2 := by
    rw [← real_strict.{u}.lt_iff_lt,real_abs,map_sub,map_div₀,map_ofNat,map_ofNat,
      map_div₀,map_one,map_pow,map_ofNat,abs_lt]
    norm_num at l r ⊢; constructor <;> linarith
  have q := dyadic_prefix unitScale.{u} (k := 3) (by norm_num) near
  rw [unit_val,one_mul,one_mul] at q
  have e := extends_antisymm (simplest p m) q
  have eq : candidate (3/4 : Surreal.{u}) = 2 := by
    rw [map_div₀,map_ofNat,map_ofNat] at e
    rw [← e,on_real,Real.exp_log (by norm_num),map_ofNat]
  have b := bounds taylor_bounds (show (0 : Surreal.{u}) ≠ 3/4 by norm_num)
    (canonical_good taylor_bounds _) (canonical_good taylor_bounds _)
    (a := T (3/4) 2) (by
      rw [_root_.sub_zero]
      exact ⟨zero_lt_one.trans_le (at_least_one (by norm_num) _),2,by rw [weight,if_pos (by norm_num)]⟩)
  rw [at_zero,eq] at b
  norm_num [T,Finset.sum_range_succ,Nat.factorial] at b

end Dissertation.Phase2.Compounds.Exponential
