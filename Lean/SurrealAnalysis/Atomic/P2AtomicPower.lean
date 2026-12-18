import SurrealAnalysis.Atomic.P2AtomicRoot

/-! Power comparison of clamped monomials is a slot-free adjunction.
It detects equality of the indices used for the double omega map. -/
noncomputable section
universe u
namespace Dissertation.Phase2.AtomicAdmission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Compounds.Syntax Cuesta
open scoped Dissertation.Phase2.Cuesta Classical
local notation "W" => omegaMap
variable {x y z : Surreal.{u}} {A : Sides.{u}}

open GeneticLeading (M p mp pp checkTerm checkRule two pair)
open Dissertation.B045 (Dom)
open Dissertation.B047 (posDom)
open Dissertation.CutReview (om_zero om_strict)
open Dissertation.Selectors (step binary)
open Dissertation.B045.Address (chain_prefix)
open Signs.Growth (h h_strict h_uniform h_canonical half_eq)

def test (x y : Surreal.{u}) : Surreal.{u} := if Dom (e x) (e y) then 1 else 0
def trial (n : ULift.{u} ℕ) : Op.{u} 2 :=
  fun t => step (M (t 1)^n.down - M (t 0)) - 1

theorem trial_gen (n : ULift.{u} ℕ) : Generated (trial n) := by
  have k (j : ℕ) : Generated (fun t : Inputs.{u} 2 => M (t 1)^j) := by
    induction j with
    | zero => simp only [pow_zero]; exact .literal _
    | succ j ih => simp_rw [pow_succ]; exact ih.mul (Mgen (.coord _))
  exact (step_gen ((k _).sub (Mgen (.coord 0)))).sub (.literal _)

theorem trial_eq (a : Inputs.{u} 2) (n : ℕ) :
    trial (ULift.up n) a = if e (a 0) ≤ n * e (a 1) then 0 else -1 := by
  have eq : M (a 0) ≤ M (a 1)^n ↔ e (a 0) ≤ n * e (a 1) := by
    rw [← nsmul_eq_mul,← om_strict.le_iff_le (a := e (a 0)),omega_nsmul]
    rfl
  simp only [trial,step,← not_le,sub_nonneg,eq]
  split
  next _ => simp
  next k => rw [if_pos (not_not.mp k)]; simp

theorem test_gen : Generated (binary test.{u}) := by
  refine .adj (G := trial) (ar := two) checkRule trial_gen ⟨by decide,
    ⟨fun _ _ _ _ _ => zero_lt_one,fun i => nomatch i⟩,Compounds.Eval.equiv_uniformity.mp ?_⟩
  intro a C q
  let f := fun n : ULift.{u} ℕ => trial n a
  have eq : Compounds.Eval.output (checkRule.eval trial (binary test)) q =
      (⟨Set.range f,∅⟩ : Sides.{u}) := by
    unfold Compounds.Eval.output Rule.eval
    dsimp only
    congr 1
    · apply slot_free
      · intro _
        simp [checkRule,checkTerm,Fraction.slots,Polynomial.slots,Affine.slots]
      intro i v
      simp [Fraction.value,Fraction.den,checkRule,checkTerm,Polynomial.value,Affine.value,
        f,two,Fin.sum_univ_two]
    ext y
    rw [mem_iff]
    exact ⟨fun ⟨i,_⟩ => PEmpty.elim i,fun h => False.elim h⟩
  rw [eq]
  change Presents _ (test (a 0) (a 1))
  unfold test Dom
  rw [abs_of_nonneg (nonneg _),abs_of_nonneg (nonneg _)]
  split
  next d =>
    obtain ⟨n,k⟩ := d
    refine ⟨⟨?_,fun _ m => False.elim m⟩,fun z r => first_positive.2 z ⟨?_,fun _ m => False.elim m⟩⟩
    · rintro _ ⟨⟨j⟩,rfl⟩
      unfold f
      rw [trial_eq]
      split <;> norm_num
    rintro _ rfl
    exact r.1 _ ⟨⟨n⟩,(trial_eq a n).trans (if_pos k)⟩
  next d =>
    refine ⟨⟨?_,fun _ m => False.elim m⟩,fun _ _ => (Signs.zero_prefix _).1⟩
    rintro _ ⟨⟨j⟩,rfl⟩
    unfold f
    rw [trial_eq,if_neg (fun k => d ⟨j,k⟩)]
    exact neg_lt_zero.mpr zero_lt_one

def T (x : Surreal.{u}) : Surreal.{u} := if 0 < e x then W (h (ind (e x))) else 1
def D (n : ℕ) (x : Surreal.{u}) := Q^[n] (M x)

theorem eW (k : 0 ≤ x) : e (W x) = x := by
  have l := om_strict.monotone k
  rw [om_zero] at l
  rw [e,p,max_eq_right l,ind_omega]

theorem dyadic (n : ℕ) (x : Surreal.{u}) : D n x = W (e x / 2^n) := by
  unfold D
  induction n with
  | zero => simp [GeneticLeading.M,e]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Q,eW (div_nonneg (nonneg _) (by positivity)),
      div_div,pow_succ]


theorem hpos (a : Surreal.{u}) : 0 < h a := Dissertation.Inverse.h_positive h_canonical _

theorem small_part (p : 0 < x) (n : ℕ) : h (ind x) < x / 2^n := by
  obtain ⟨k,t⟩ := (ind_spec p.ne').2
  rw [abs_of_pos p,abs_of_pos (omega_pos _)] at t
  have w := (h_canonical (ind x)).1.2 _ (.inr ⟨k+n,rfl⟩)
  dsimp only at w
  rw [half_eq,one_div,inv_mul_eq_div,pow_add,← div_div] at w
  exact w.trans_le (div_le_div_of_nonneg_right
    ((div_le_iff₀ (by positivity)).mpr (t.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_two_pow k).le) p.le))) (by positivity))


theorem T_pos (x : Surreal.{u}) : 0 < T x := by
  unfold T
  split
  · exact omega_pos _
  exact zero_lt_one

theorem weak (l : x ≤ y) : Dom (e x) (e y) := posDom (nonneg x) (mono_e l)

theorem compare (a : 0 < e y) (l : x ≤ y) (d : ¬ Dom (e y) (e x)) :
    ∃ b, T x = W b ∧ b < h (ind (e y)) := by
  unfold T
  split
  next p =>
    exact ⟨_,rfl,h_strict (lt_of_le_of_ne ((ind_le_ind p.ne' a.ne').mpr (weak l))
      (fun t => d ((ind_le_ind a.ne' p.ne').mp t.ge)))⟩
  exact ⟨0,om_zero.symm,hpos _⟩

theorem T_same (r : Dom (e x) (e y)) (s : Dom (e y) (e x)) : T x = T y := by
  have f {a b : Surreal.{u}} (d : Dom (e a) (e b)) (p : 0 < e a) : 0 < e b := by
    obtain ⟨n,k⟩ := d
    rw [abs_of_nonneg (nonneg _),abs_of_nonneg (nonneg _)] at k
    exact pos_of_mul_pos_right (p.trans_le k) (by positivity)
  unfold T
  by_cases p : 0 < e x
  · have q := f r p
    rw [if_pos p,if_pos q,le_antisymm ((ind_le_ind p.ne' q.ne').mpr r)
      ((ind_le_ind q.ne' p.ne').mpr s)]
  rw [if_neg p,if_neg (mt (f s) p)]

def proj2 (A : Sides.{u}) : Sides.{u} :=
  ⟨{a | ∃ v ∈ A.L, 0 < e v ∧ ind (e v) = a},(fun t => ind (e t)) '' A.R⟩

def StrictSides (A : Sides.{u}) (x : Surreal.{u}) :=
  (∀ v ∈ A.L, ¬ Dom (e x) (e v)) ∧ (∀ w ∈ A.R, ¬ Dom (e w) (e x))

theorem proj2_good (p : Presents A x) (a : 0 < e x) (s : StrictSides A x) :
    Presents (proj2 A) (ind (e x)) := by
  have r := projected p (by
    rintro t (m|m) eq
    · exact s.1 _ m (eq ▸ Dom.refl _)
    exact s.2 _ m (eq ▸ Dom.refl _))
  refine ⟨⟨?_,?_⟩,fun t k => ?_⟩
  · rintro _ ⟨v,m,l,rfl⟩
    exact lt_of_not_ge (fun w => s.1 v m ((ind_le_ind a.ne' l.ne').mp w))
  · rintro _ ⟨v,m,rfl⟩
    have l := a.trans_le (mono_e (p.1.2 _ m).le)
    exact lt_of_not_ge (fun w => s.2 v m ((ind_le_ind l.ne' a.ne').mp w))
  have l : Between (proj A) (W t) := by
    constructor
    · rintro _ ⟨v,m,rfl⟩
      rcases (nonneg v).eq_or_lt with b|b
      · rw [← b]; exact omega_pos _
      exact lt_of_not_ge fun w => (k.1 _ ⟨v,m,b,rfl⟩).not_le
        ((le_ind_iff b.ne').mpr (posDom (omega_pos _).le w))
    rintro _ ⟨v,m,rfl⟩
    have b := a.trans_le (mono_e (p.1.2 _ m).le)
    exact lt_of_not_ge fun w => (k.2 _ ⟨v,m,rfl⟩).not_le
      ((ind_le_iff b.ne').mpr (posDom b.le w))
  have z := chain_prefix (omega_first a (ind_spec a.ne')) (simplest r l)
  by_cases eq : W (ind (e x)) = W t
  · rw [om_strict.injective eq]
  exact (omega_prior_iff.mp ⟨z,eq⟩).1.1

theorem root_cofinal (p : 0 < x) (n : ℕ) :
    ∃ j : ℕ, x / 2^j ≤ Surreal.powHalf n * W (ind x) := by
  obtain ⟨k,t⟩ := (ind_spec p.ne').1
  rw [abs_of_pos p,abs_of_pos (omega_pos _)] at t
  refine ⟨k+n,?_⟩
  rw [half_eq,one_div,inv_mul_eq_div,pow_add,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (t.trans (by
    rw [mul_comm (W _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow k).le)
      (omega_pos _).le))) (by positivity)

theorem test_choose (i j : Fin 3) {a b : Op.{u} 3} (ha : Generated a) (hb : Generated b) :
    Generated (fun t => if Dom (e (t i)) (e (t j)) then a t else b t) := by
  have k : Generated (fun t : Inputs.{u} 3 => test (t i) (t j)) :=
    GeneticLeading.apply_two test_gen (.coord i) (.coord j)
  exact choose_gen k (fun _ => rfl) ha hb

theorem small_choose {a b : Op.{u} 3} (ha : Generated a) (hb : Generated b) :
    Generated (fun t => if 0 < e (t 0) then a t else b t) := by
  have k := step_gen ((Generated.literal.{u} (n := 3) 1).sub (Mgen (.coord 0)))
  apply choose_gen ((Generated.literal 1).sub k) _ ha hb
  intro t
  have f : 1 < M (t 0) ↔ 0 < e (t 0) := by
    simpa only [om_zero] using (om_strict.lt_iff_lt (a := (0 : Surreal.{u})) (b := e (t 0)))
  simp only [step,sub_neg,f]
  split <;> simp

end Dissertation.Phase2.AtomicAdmission
