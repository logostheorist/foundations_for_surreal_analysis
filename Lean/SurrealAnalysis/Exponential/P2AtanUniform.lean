import SurrealAnalysis.Exponential.P2AtanField

/-! A partial genetic extension of real arctangent on the full surreal
unit interval. Only in-domain recursive slots are used. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Compounds.Atan
open Dissertation.B025 Dissertation.SurdReview Cuesta Signs
open scoped Dissertation.Phase2.Cuesta
open Exponential (option_iff)

abbrev D := Set.Icc (0 : Surreal.{u}) 1
def A := IntervalRule.value D.{u} step
theorem uniform (tr : RCFTransfer.{u}) {x : Surreal.{u}} {P : Sides}
    (hx : x ∈ D) (p : Presents P x) :
    Presents (IntervalRule.sides D step A x P) (A x) :=
  IntervalRule.uniform (laws (transfer tr)) hx p

theorem zero (tr : RCFTransfer.{u}) : A.{u} 0 = 0 := by
  have g := IntervalRule.canonical_good (laws (transfer tr)) (x := 0) ⟨le_rfl,zero_le_one⟩
  apply extends_antisymm _ (zero_prefix _)
  apply simplest g
  have no (y : Surreal.{u}) (h : y ∈ IntervalRule.slots D (canonical 0)) : False := by
    have z := prior_shorter (option_iff.mp h.1)
    rw [Dissertation.B060.length_zero] at z
    exact not_lt_of_ge (Ordinal.zero_le _) z
  constructor <;> rintro _ ⟨y,h,_⟩ <;> exact (no y h).elim

theorem lift_poly (x : ℝ) (n : ℕ) : real.{u} (poly x n) = poly (real x) n := by
  induction n with
  | zero => simp [poly]
  | succ n ih => simp [poly,ih,map_ofNat]

theorem lift_step (x y : ℝ) (n : ℕ) : real.{u} (step x y n) = step (real x) (real y) n := by
  simp only [step,real_strict.lt_iff_lt]
  split <;> simp [lift_poly,gap]

theorem mem {r : ℝ} : real.{u} r ∈ D ↔ r ∈ Set.Icc 0 1 := by
  rw [D,Set.mem_Icc,← map_zero real,← map_one real,real_strict.le_iff_le,real_strict.le_iff_le]
  rfl

theorem squeeze {r s : ℝ} (hr : r ∈ Set.Icc 0 1) (ne : r ≠ 0)
    (lo : ∀ n, step 0 r n < s) (hi : ∀ n, s + step r 0 n < 0) : s = Real.arctan r := by
  by_contra h
  have p := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,k⟩ := exists_nat_gt (1 / |s - Real.arctan r|)
  have e : 1 / (n+1:ℝ) < |s - Real.arctan r| := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ p).mp (by linarith)
  have a : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have l := loss_le a hr ne.symm n
  have b := loss_le hr a ne n
  rw [loss, Real.arctan_zero] at l b
  exact e.not_le (abs_le.mpr ⟨by linarith [lo n],by linarith [hi n]⟩)

theorem on_real (tr : RCFTransfer.{u}) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    A.{u} (real r) = real (Real.arctan r) := by
  induction r using (InvImage.wf (fun r => Dissertation.B060.length (real.{u} r)) wellFounded_lt).induction with
  | h r ih =>
    by_cases e : r = 0
    · rw [e,map_zero,zero tr,Real.arctan_zero,map_zero]
    have l := laws (transfer tr)
    have a := mem.{u}.mpr hr
    have g : IntervalRule.Good D step A (real.{u} r) := IntervalRule.canonical_good l a
    have b : Between (IntervalRule.sides D step A (real r) (canonical (real r)))
        (real.{u} (Real.arctan r)) := by
      constructor
      · rintro _ ⟨y,h,n,rfl⟩
        have p := option_iff.mp h.1
        obtain ⟨s,_,rfl⟩ := real_option p
        have m := mem.mp h.2
        rw [ih s (prior_shorter p) m,← lift_step,← map_add,real_strict.lt_iff_lt]
        have q := loss_pos m hr (fun t => p.2 (congrArg real t)) n
        unfold loss at q
        linarith
      rintro _ ⟨y,h,n,rfl⟩
      have p := option_iff.mp h.1
      obtain ⟨s,_,rfl⟩ := real_option p
      have m := mem.mp h.2
      rw [ih s (prior_shorter p) m,← lift_step,← map_sub,real_strict.lt_iff_lt]
      have q := loss_pos hr m (fun t => p.2 (congrArg real t.symm)) n
      unfold loss at q
      linarith
    by_contra bad
    obtain ⟨s,_,k⟩ := real_option ⟨simplest g b,bad⟩
    have z : real.{u} 0 ∈ D := mem.mpr ⟨le_rfl,zero_le_one⟩
    have gz : IntervalRule.Good D step A (real.{u} 0) := IntervalRule.canonical_good l z
    have nz : real.{u} r ≠ real 0 := real.injective.ne e
    have u : A.{u} (real 0) = real 0 := by rw [map_zero,zero tr]
    apply bad
    refine k.trans (congrArg real (squeeze hr e ?_ ?_))
    · intro n
      have v := IntervalRule.bound l z a nz.symm gz g n
      rw [k,u,← lift_step,← map_add,real_strict.lt_iff_lt,zero_add] at v
      exact v
    intro n
    have v := IntervalRule.bound l a z nz g gz n
    rwa [k,u,← lift_step,← map_add,real_strict.lt_iff_lt] at v

end Dissertation.Phase2.Compounds.Atan
