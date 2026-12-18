import SurrealAnalysis.FirstWitness.FamilyHeights
import SurrealAnalysis.Prefixes.SupportBlocks

/-! Assemble the individual applications. All analytic, scale and
representation hypotheses are visible in the audit. -/
noncomputable section
universe u
namespace Dissertation.LogAtomic
open Ordinal Dissertation.B060 Dissertation.SurdReview Dissertation.Inverse Dissertation.B025
local notation "ord" => Ordinal.toSurreal
variable {e l f : Surreal.{u} → Surreal.{u}}
variable {k m : Surreal.{u} → Surreal.{u}} {g : Ordinal.{u} → Ordinal.{u}}

def Calibrated (f : Surreal.{u} → Surreal.{u}) :=
  (∀ x, length (f x) ≤ eps (length x)) ∧
  VR f = 1 ∧ BVR f = 1 ∧
  (∀ i, Preserves f (zeta i)) ∧
  (∀ T, Preserves f T ↔ T = 0 ∨ ∃ i, T = zeta i ∨ T = Order.succ (zeta i)) ∧
  IsLeast {T | 0 < T ∧ Preserves f T} (zeta 0)

theorem Bounds.calibration (b : Bounds f) : Calibrated f :=
  ⟨pointwise b.upper,b.ranks.1,b.ranks.2,zeta_closed b.upper,fun _ => b.spectrum,b.first⟩

theorem cluster (a : Analytic e l) (sc : ExpScale e g)
    (kc : KCut e l k) (kp : InfiniteLogs k l) (ki : StrictMono k)
    (kz : k 0 = ord omega0) (sep : ∀ x y, x < y → e (k x) < k y)
    (mc : LCut e l m) (mp : InfiniteLogs m l) (mi : StrictMono m)
    (mz : m 0 = ord omega0) (su : ∀ x, m (x+1) = e (m x)) :
    Calibrated k ∧ Calibrated m ∧ k 1 = ord (eps 0) ∧ m (ord omega0) = ord (eps 0) ∧
    IsLeast {t | 0 < t ∧ Preserves k t ∧ Preserves m t} (zeta 0) ∧
    IsLeast {t | FieldTree e l t ∧ Preserves k t ∧ Preserves m t} (zeta 0) ∧
    ∀ t, FieldTree e l t ∧ TotalGraph k t ∧ TotalGraph m t ↔ ∃ i, t = zeta i := by
  have bk := k_bounds a kp kc sc ki kz sep
  have bm := l_bounds a mp mc sc mi mz su
  exact ⟨bk.calibration,bm.calibration,kappa_one a kc bk kz bm mc mz su,
    lambda_omega a mc bm mz su,first_pair bk bm,first_family a bk bm,
    fun _ => graph_spectrum a bk bm⟩

/-- On positive infinite inputs, the inequalities defining the class
of omega. The witness below uses exactly one iterate. -/
def omegaClass (e l : Surreal.{u} → Surreal.{u}) :=
  {x | (∀ n : ℕ, low n < x) ∧ ∃ n : ℕ, l^[n] (ord omega0) ≤ x ∧ x ≤ e^[n] (ord omega0)}

theorem strict_class (e l : Surreal.{u} → Surreal.{u}) (i : Ordinal.{u})
    (lo : l (ord omega0) < ord omega0) (hi : ord omega0 + 1 ≤ e (ord omega0)) :
    (omegaClass e l ∩ tree (eps i)).Nonempty ∧
    omegaClass e l ∩ tree (eps i) ⊂ omegaClass e l := by
  apply strict_trace (C := fun _ => omegaClass e l)
  intro x left right
  exact ⟨fun n => (toSurreal.strictMono (nat_lt_omega0 n)).trans_le left,
    1,lo.le.trans left,right.le.trans hi⟩

open Dissertation.B045 Dissertation.B045.Scale Dissertation.B047 Dissertation.LeaderGraph

/-- A single bound below the cutoff works for all exponents of one
output. No assumption about regularity of the cutoff is needed. -/
theorem support_at {x : Surreal.{u}} {i : Ordinal.{u}} (hx : length x < eps i) :
    nu x < eps i ∧ ∃ d < eps i, ∀ s ∈ active x, length (power s) < d := by
  let D := Ordinal.nadd (length x) (length x)
  have small : D < eps i := nadd_lt_omega_fixed (eps_omega_fixed _) hx hx
  refine ⟨(support_shorter _).trans_lt hx,Order.succ D,(eps_limit _).succ_lt small,?_⟩
  intro s hs
  have h : Leader (term x s) (power s) := by
    rw [Leader,scale_value]
    exact ⟨size_of_term x s,term_dom hs⟩
  apply Order.lt_succ_iff.mpr
  exact ((leader_bound h).1.trans (leader_bound h).2).trans (by
    rw [term,sub_eq_add_neg]
    refine (length_add_le _ _).trans ?_
    rw [length_neg]
    exact nadd_le_nadd (s.strict.shorter x) (s.weak.shorter x))

theorem output_support (b : Bounds f) {x : Surreal.{u}} {i : Ordinal.{u}}
    (hx : length x < zeta i) :
    nu (f x) < zeta i ∧ ∃ d < zeta i, ∀ s ∈ active (f x), length (power s) < d := by
  have fix : eps (zeta i) = zeta i := phi_fixed (by norm_num : (1 : Ordinal.{u}) < 2) i
  have h := support_at (i := zeta i) ((zeta_closed b.upper i x hx).trans_eq fix.symm)
  rwa [fix] at h

end Dissertation.LogAtomic
