import SurrealAnalysis.Atomic.P2AtomicGrammar
import SurrealAnalysis.Atomic.P2SignAtomicSimple

/-! Square root on the leading monomial of max(1,x). -/
noncomputable section
universe u
namespace Dissertation.Phase2.AtomicAdmission
open Dissertation.SurdReview Dissertation.SurdReview.Genetic Dissertation.B025
open Compounds.Syntax Cuesta
open scoped Dissertation.Phase2.Cuesta Classical
local notation "W" => omegaMap
variable {x y z : Surreal.{u}} {A : Sides.{u}}

open GeneticLeading (M p mp pp)
open Dissertation.B047 (posDom)
open Dissertation.CutReview (om_zero om_strict)
open Dissertation.B045 (Dom)
open Dissertation.B045.Address (chain_prefix)
open Dissertation.Selectors (step)
open Signs.Atomic (Large)
def e (x : Surreal.{u}) := ind (p x)
def Q (x : Surreal.{u}) := W (e x / 2)

theorem mono_e : Monotone e.{u} := fun x y h =>
  (ind_le_ind (pp x).ne' (pp y).ne').mpr (posDom (pp x).le (max_le_max le_rfl h))

theorem nonneg (x : Surreal.{u}) : 0 ≤ e x := by
  rw [← ind_one]
  exact (ind_le_ind one_ne_zero (pp x).ne').mpr
    (posDom zero_le_one (le_max_left _ _))

theorem lt_of_e (l : e x < y) : x < W y := by
  apply lt_of_not_ge
  intro h
  exact l.not_le ((le_ind_iff (pp x).ne').mpr
    (posDom (omega_pos y).le (h.trans (le_max_right _ _))))

theorem gt_of_e (l : y < e x) (h : 0 ≤ y) : W y < x := by
  have t : W y < p x := lt_of_not_ge fun k =>
    l.not_le ((ind_le_iff (pp x).ne').mpr (posDom (pp x).le k))
  exact (lt_max_iff.mp t).resolve_left (not_lt_of_ge (om_zero ▸ om_strict.monotone h))

theorem above_one (h : 0 < e x) : 1 < x := by simpa only [om_zero] using gt_of_e h le_rfl

theorem lead_prefix (h : 0 < e x) : Extends (W (e x)) x := by
  have t := omega_first (pp x) (GeneticLeading.arch x)
  have k : Extends (W (e x)) (p x) := t
  rwa [show p x = x from max_eq_right (above_one h).le] at k

def proj (A : Sides.{u}) : Sides.{u} := ⟨e '' A.L,e '' A.R⟩

theorem projected (h : Presents A x) (neq : ∀ t ∈ A.L ∪ A.R, e t ≠ e x) :
    Presents (proj A) (e x) := by
  refine ⟨⟨?_,?_⟩,fun y w => ?_⟩
  · rintro _ ⟨t,r,rfl⟩
    exact lt_of_le_of_ne (mono_e (h.1.1 _ r).le) (neq _ (.inl r))
  · rintro _ ⟨t,r,rfl⟩
    exact lt_of_le_of_ne (mono_e (h.1.2 _ r).le) (neq _ (.inr r)).symm
  rcases (nonneg x).eq_or_lt with a|a
  · rw [← a,Dissertation.B060.length_zero]
    exact Ordinal.zero_le _
  have t : 0 ≤ y := by
    by_contra! q
    have l : Between A 0 :=
      ⟨fun v m => False.elim ((w.1 _ ⟨v,m,rfl⟩).trans q |>.not_le (nonneg v)),
       fun _ m => zero_lt_one.trans ((above_one a).trans (h.1.2 _ m))⟩
    exact (zero_lt_one.trans (above_one a)).ne (Signs.extends_antisymm
      (Signs.zero_prefix _) (simplest h l))
  have v : Between A (W y) :=
    ⟨fun _ m => lt_of_e (w.1 _ ⟨_,m,rfl⟩),fun _ m => gt_of_e (w.2 _ ⟨_,m,rfl⟩) t⟩
  have z := chain_prefix (lead_prefix a) (simplest h v)
  by_cases eq : W (e x) = W y
  · rw [om_strict.injective eq]
  exact (omega_prior_iff.mp ⟨z,eq⟩).1.1

theorem bracket {a : Surreal.{u}} (l : W a / 2 < z) (r : z < W a + W a) :
    Extends (W a) z := by
  have t := (half_pos (omega_pos a)).trans l
  apply omega_first t
  constructor
  · refine ⟨2,?_⟩
    rw [abs_of_pos t,abs_of_pos (omega_pos _),Nat.cast_ofNat,two_mul]
    exact r.le
  refine ⟨2,?_⟩
  rw [abs_of_pos t,abs_of_pos (omega_pos _),Nat.cast_ofNat,mul_comm]
  exact ((div_lt_iff₀ zero_lt_two).mp l).le

theorem Mgen {n} {a : Op.{u} n} (h : Generated a) :
    Generated (fun t => M (a t)) :=
  compose (g := M) GeneticLeading.M_generated h

theorem step_gen {n} {a : Op.{u} n} (h : Generated a) :
    Generated (fun t => step (a t)) :=
  compose (g := step) generated_step h

theorem guard_e {a b : Op.{u} 3} (ha : Generated a) (hb : Generated b) :
    Generated (fun t => if e (t 1) = e (t 0) then a t else b t) := by
  have k := Mgen (Generated.coord.{u} (0 : Fin 3) (n := 3))
  have l := Mgen (Generated.coord.{u} (1 : Fin 3) (n := 3))
  apply choose_gen ((step_gen (k.sub l)).mul (step_gen (l.sub k))) _ ha hb
  intro t
  change step (W (e (t 0)) - W (e (t 1))) * step (W (e (t 1)) - W (e (t 0))) = _
  rcases lt_trichotomy (e (t 1)) (e (t 0)) with h|h|h
  · simp [step,h.ne,sub_neg.mpr (om_strict h)]
  · simp [step,h]
  · simp [step,h.ne',sub_neg.mpr (om_strict h)]

def baseQ (b : Bool) : Line.{u} :=
  if b then fixed (fun t => M (t 0)+1) ((Mgen (.coord 0)).add (.literal _))
  else fixed (fun _ => 0) (.literal _)

def rowQ (b c : Bool) (n : ℕ) : Line.{u} :=
  let scale : Surreal.{u} := if b then (2^n)⁻¹ else n
  let tie : Surreal.{u} := if b then 2 else 1/2
  let j : Fin 3 := if b = c then 1 else 0
  ⟨some c,fun t => if e (t 1) = e (t 0) then t 2 * tie * M (t 1)
                  else t 2 * scale * M (t j),
    fun t => M (t 1),
    guard_e (((Generated.coord 2).mul (.literal _)).mul (Mgen (.coord 1)))
      (((Generated.coord 2).mul (.literal _)).mul (Mgen (.coord j))),
    Mgen (.coord 1),fun _ _ => mp _⟩

abbrev Idx (_ : Bool) := ℕ ⊕ Bool × ℕ
def ruleQ (b : Bool) : Idx b → Line.{u}
  | .inl _ => baseQ b
  | .inr (c,n) => rowQ b c n

def qopt (b c : Bool) (n : ℕ) (x t : Surreal.{u}) :=
  if e t = e x then (if b then Q t + Q t else Q t / 2)
  else
    let m := W (if b = c then e t / 2 else e x - e t / 2)
    if b then m / 2^n else m * n

theorem rowQ_eq (b c : Bool) (n : ℕ) (x : Surreal.{u}) (A : Sides.{u}) :
    termVals (rowQ b c n) Q x A = qopt b c n x '' side A c := by
  unfold termVals rowQ
  dsimp only
  apply Set.image_congr
  intro t _
  have j : Q t * M x / M t = W (e x - e t / 2) := by
    rw [div_eq_iff (mp _).ne']
    change W (e t/2) * W (e x) = _ * W (e t)
    rw [← omega_add,← omega_add]
    congr 1
    ring
  have k := (mp t).ne'
  cases b <;> cases c <;> by_cases l : e t = e x <;>
    simp [qopt,triple,l,mul_div_cancel_right₀ _ k,← j,
      show W (e t / 2) = Q t from rfl] <;> ring

theorem qvals (b : Bool) :
    y ∈ vals ruleQ b Q x A ↔ y = (if b then M x + 1 else 0) ∨
      ∃ c n t, t ∈ side A c ∧ qopt b c n x t = y := by
  constructor
  · rintro ⟨n|⟨c,n⟩,a⟩
    · left
      cases b <;> simpa [ruleQ,termVals,baseQ,fixed,triple] using a
    rw [ruleQ,rowQ_eq] at a
    exact .inr ⟨c,n,a⟩
  rintro (rfl|⟨c,n,a⟩)
  · refine ⟨.inl 0,?_⟩
    cases b <;> simp [ruleQ,termVals,baseQ,fixed,triple]
  exact ⟨.inr (c,n),by rw [ruleQ,rowQ_eq]; exact a⟩

theorem Q_between (h : Presents A x) : Between (result ruleQ Q x A) (Q x) := by
  have k : 0 < Q x := omega_pos _
  constructor
  · intro y hy
    rcases (qvals false).mp hy with rfl|⟨c,n,t,m,rfl⟩
    · exact k
    unfold qopt
    split
    next a => simpa [Q,a] using half_lt_self k
    next a =>
      apply omega_multiple_lt
      cases c
      · exact div_lt_div_of_pos_right (lt_of_le_of_ne (mono_e (h.1.1 _ m).le) a) zero_lt_two
      have l := lt_of_le_of_ne (mono_e (h.1.2 _ m).le) (Ne.symm a)
      simp only [Bool.false_eq_true,if_false]
      linarith only [l]
  intro y hy
  rcases (qvals true).mp hy with rfl|⟨c,n,t,m,rfl⟩
  · exact lt_add_of_le_of_pos (om_strict.monotone (half_le_self (nonneg x))) zero_lt_one
  unfold qopt
  split
  next a => simpa [Q,a] using lt_add_of_pos_right (Q x) k
  next a =>
    apply omega_div_lt
    cases c
    · have l := lt_of_le_of_ne (mono_e (h.1.1 _ m).le) a
      simp only [Bool.true_eq_false,if_false]
      linarith only [l]
    exact div_lt_div_of_pos_right (lt_of_le_of_ne (mono_e (h.1.2 _ m).le) (Ne.symm a)) zero_lt_two

open Arithmetic (product corner product_uniform)
theorem Q_uniform (h : Presents A x) : Presents (result ruleQ Q x A) (Q x) := by
  refine ⟨Q_between h,fun z hz => ?_⟩
  by_cases eq : ∃ c t, t ∈ side A c ∧ e t = e x
  · obtain ⟨c,t,m,a⟩ := eq
    have l := hz.1 _ ((qvals false).mpr (.inr ⟨c,0,t,m,rfl⟩))
    have r := hz.2 _ ((qvals true).mpr (.inr ⟨c,0,t,m,rfl⟩))
    simp only [qopt,Q,a,if_true,Bool.false_eq_true,if_false] at l r
    exact (bracket l r).1
  have neq (c : Bool) (t : Surreal.{u}) (m : t ∈ side A c) : e t ≠ e x :=
    fun a => eq ⟨c,t,m,a⟩
  have j := projected h (fun t m => m.elim (neq false t) (neq true t))
  have s := product_uniform j Compounds.half_value
  rw [← mul_div_assoc,mul_one] at s
  apply (omega_uniform s).2 z
  constructor
  · rintro _ (rfl|⟨u,⟨d,b,⟨⟨t,m,rfl⟩,rfl⟩|⟨⟨t,m,rfl⟩,rfl⟩,rfl⟩,n,rfl⟩)
    · exact hz.1 _ ((qvals false).mpr (.inl rfl))
    · refine hz.1 _ ((qvals false).mpr (.inr ⟨false,n,t,m,?_⟩))
      simp [qopt,neq false t m,Arithmetic.corner,div_eq_mul_inv]
    refine hz.1 _ ((qvals false).mpr (.inr ⟨true,n,t,m,?_⟩))
    simp [qopt,neq true t m,Arithmetic.corner,div_eq_mul_inv]
    left
    congr 1
    ring
  rintro _ ⟨u,⟨d,b,⟨⟨t,m,rfl⟩,rfl⟩|⟨⟨t,m,rfl⟩,rfl⟩,rfl⟩,n,rfl⟩
  · refine hz.2 _ ((qvals true).mpr (.inr ⟨false,n,t,m,?_⟩))
    simp [qopt,neq false t m,Arithmetic.corner,div_eq_mul_inv]
    congr 1
    ring
  refine hz.2 _ ((qvals true).mpr (.inr ⟨true,n,t,m,?_⟩))
  simp [qopt,neq true t m,Arithmetic.corner,div_eq_mul_inv]

theorem Q_generated : Generated (liftOne Q.{u}) := generate ruleQ Q (fun _ _ => Q_uniform)

end Dissertation.Phase2.AtomicAdmission
