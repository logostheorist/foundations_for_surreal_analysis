import SurrealAnalysis.Paths.P2BMBase
import SurrealAnalysis.Exponential.P2ExpHahn
import SurrealAnalysis.BirthdayFields.P2SignInverse
import SurrealAnalysis.Hierarchy.P2SignCalibration

/-! B233. Bound the second exponents along a path, allowing arbitrarily
late hits. A single ordinal below the cutoff works for every branch. -/
noncomputable section
universe u v
namespace Dissertation.Phase2.Paths
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.B060
open NormalForm Cuesta Signs.Atomic Compounds.Exponential Truncations Dissertation.GeneralRank
open scoped Dissertation.Phase2.Cuesta Classical
local notation "Atom" => LogAtomic logValue
open Ordinal Signs.Facts
open scoped NaturalOps
variable {x y : Surreal.{u}} {i : Ordinal.{u}}

def Exponents (x : Surreal.{u}) (a : Ordinal.{u}) :=
  ∀ e ∈ Scale.active x, length (power e) ≤ a

def HStep : Prop := ∀ a : Surreal.{u}, Exponents (Signs.Growth.h a) (length a + 1)

theorem subexponents (x : Surreal.{u}) : Exponents x (length x) :=
  fun _ m => (omega_lower _).trans (scale_shorter m)

theorem term_index_mem (t : y ∈ terms x) :
    ∃ e ∈ Scale.active x, power e = ind y := by
  obtain ⟨⟨e,h⟩,rfl⟩ := t
  exact ⟨e,h,Dissertation.CutReview.om_strict.injective
    ((scale_value e).trans (term_index h).symm)⟩

theorem log_next (t : y ∈ terms (ell x)) :
    ∃ e ∈ Scale.active (ind x), ind y = Signs.Growth.h (power e) := by
  obtain ⟨d,m,h⟩ := term_index_mem t
  have q : ell x = (form (ind x)).pushH.total := by
    have v : (form (ind x)).total = ind x := seriesEquivalence.apply_symm_apply _
    exact (congrArg (fun z => logValue (omegaMap z)) v.symm).trans (Series.log_formula _)
  rw [q] at m
  obtain ⟨j,u,_⟩ := ((form (ind x)).pushH.represents_total d _).mp
    ⟨rfl,d.nonzero_iff.mpr m⟩
  exact ⟨_,((supportIso (ind x)).symm j).property,h.symm.trans u.symm⟩

theorem depth (step : HStep.{u}) (P : Branch x) (n : ℕ) :
    Exponents (ind (P.val n)) (length x + n) := by
  induction n with
  | zero =>
    obtain ⟨e,m,t⟩ := term_index_mem P.property.1
    rw [← t,Nat.cast_zero,add_zero]
    exact fun _ h => (subexponents _ _ h).trans (subexponents x e m)
  | succ n ih =>
    obtain ⟨e,m,t⟩ := log_next (P.property.2 n)
    rw [t,Nat.cast_succ,← add_assoc]
    exact fun _ h => (step _ _ h).trans (Order.succ_le_succ (ih e m))

theorem indices_short (step : HStep.{u}) (P : Branch x) (n : ℕ) :
    length (ind (P.val n)) < omega0 ^ (length x + omega0) := by
  cases n with
  | zero =>
    obtain ⟨e,m,t⟩ := term_index_mem P.property.1
    rw [← t]
    exact (subexponents x e m).trans_lt ((lt_add_of_pos_right _ omega0_pos).trans_le
      (right_le_opow _ one_lt_omega0))
  | succ n =>
    obtain ⟨e,m,t⟩ := log_next (P.property.2 n)
    rw [t]
    apply (Dissertation.Inverse.h_length Signs.Growth.h_canonical _).trans_lt
    apply (isNormal_opow one_lt_omega0).strictMono
    apply (Order.succ_le_succ (depth step P n e m)).trans_lt
    change length x + (n : Ordinal.{u}) + 1 < _
    rw [add_assoc,← Nat.cast_succ]
    exact add_lt_add_left (nat_lt_omega0 _) _

theorem finite_room (p : length x < eps i) : length x + omega0 < eps i :=
  (add_le_nadd _ _).trans_lt (nadd_lt_omega_fixed (eps_omega_fixed _) p
    (Dissertation.LogAtomic.omega_lt_eps _))

theorem omega_room {a : Ordinal.{u}} (p : a < eps i) : omega0 ^ a < eps i :=
  ((isNormal_opow one_lt_omega0).strictMono p).trans_eq (eps_omega_fixed _)

theorem path_terms (step : HStep.{u}) (p : length x < eps i) :
    ∃ b < eps i, ∀ (P : Branch x) (n : ℕ), length (P.val n) < b := by
  let d := omega0 ^ (length x + omega0)
  refine ⟨Order.succ (omega0 ^ d),(epsilon_limit (eps_omega_fixed _)).succ_lt (omega_room (omega_room (finite_room p))),?_⟩
  intro P n
  have t : Single (P.val n) := by
    cases n with
    | zero => exact single_term P.property.1
    | succ n => exact single_term (P.property.2 n)
  have ne : P.val n ≠ 0 := by
    cases n with
    | zero => exact term_ne P.property.1
    | succ n => exact term_ne (P.property.2 n)
  obtain ⟨e,r,a⟩ := t
  have m := (leading_scale ne).1
  have z : omegaMap (ind (P.val n)) = e.val := by
    obtain ⟨⟨s,k⟩,l⟩ := m
    rw [a,← pure_eq] at k
    exact l.symm.trans (congrArg Scale.val (pure_active k).symm)
  have l := (omega_upper _).trans_lt ((isNormal_opow one_lt_omega0).strictMono
    (indices_short step P n))
  rw [z] at l
  rw [a]
  exact Order.lt_succ_iff.mpr (real_multiple l r)

end Dissertation.Phase2.Paths
