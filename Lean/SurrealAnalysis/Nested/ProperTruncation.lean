import SurrealAnalysis.Tameness.StrictPartition

/-! B096. The fixed instance z = w = 0, r = 2 of the successor clause.
This file is about the relation only. No generalized rank is assumed. -/
noncomputable section
universe u
namespace Dissertation.Selectors
open Dissertation.B045 Dissertation.B047 Dissertation.SurdReview Dissertation.CutReview
open Dissertation.B045.Scale
open scoped Classical

/-- The manuscript cuts *above* a monomial. Coefficients must be retained. -/
def Ordinary (x y : Surreal.{u}) :=
  ∃ c : Scale.{u}, ∀ d : Scale.{u}, coeff x d = if c.val < d.val then coeff y d else 0

def Pure (x : Surreal.{u}) := x ≠ 0 ∧ ∀ d ∈ active x, 0 < power d

def Before (x y : Surreal.{u}) := ∀ e ∈ active x, ∀ d ∈ active y, d.val < e.val

def a : Surreal.{u} := omegaMap 2
def b : Surreal.{u} := omegaMap 2 + omegaMap 1

theorem mono_coeff (t : Surreal.{u}) (d : Scale.{u}) :
    coeff (omegaMap t) d = if t = power d then 1 else 0 := by
  obtain ⟨e,rfl⟩ := onto t
  have h := term_coeff e.val e d
  rw [self_term] at h
  rw [scale_value]
  by_cases l : e.val = d.val
  · have k : e = d := ext_val l
    rw [k,if_pos rfl,coeff_one]
  · have ne : power e ≠ power d := fun eq =>
      l (le_antisymm (power_le.mp eq.le) (power_le.mp eq.ge))
    exact h.trans (by rw [if_neg l,if_neg ne])

theorem inner_pair : Pure a.{u} ∧ Pure b.{u} ∧ Ordinary a.{u} b ∧ a.{u} ≠ b := by
  have p : (0 : Surreal.{u}) < a := (onto _).choose.pos
  have q : (0 : Surreal.{u}) < omegaMap 1 := (onto _).choose.pos
  have r : a.{u} < b := lt_add_of_pos_right _ q
  refine ⟨⟨p.ne',?_⟩,⟨(p.trans r).ne',?_⟩,?_,r.ne⟩
  · intro d hd
    have h := d.nonzero_iff.mpr hd
    rw [a,mono_coeff] at h
    split at h
    next eq => exact eq ▸ zero_lt_two
    next => exact (h rfl).elim
  · intro d hd
    have h := d.nonzero_iff.mpr hd
    rw [b,coeff_add,Pi.add_apply,mono_coeff,mono_coeff] at h
    by_contra! l
    simp only [if_neg (l.trans_lt zero_lt_two).ne',if_neg (l.trans_lt zero_lt_one).ne',
      add_zero,ne_eq,not_true_eq_false] at h
  · obtain ⟨c,hc⟩ := onto (1 : Surreal.{u})
    refine ⟨c,fun d => ?_⟩
    simp only [a,b,coeff_add,Pi.add_apply,mono_coeff,← power_lt,hc]
    by_cases h : 1 < power d
    · rw [if_pos h,if_neg h.ne,add_zero]
    · have ne : (2 : Surreal.{u}) ≠ power d :=
        fun eq => h (one_lt_two.trans_eq eq)
      rw [if_neg h,if_neg ne]

theorem coeff_obstruction : ¬ Ordinary (1 : Surreal.{u}) 2 := by
  obtain ⟨e,z⟩ := onto (0 : Surreal.{u})
  have one : coeff 1 e = 1 := by rw [← om_zero,mono_coeff,z,if_pos rfl]
  have two : coeff 2 e = 2 := by
    rw [← one_add_one_eq_two,coeff_add,Pi.add_apply,one,one_add_one_eq_two]
  rintro ⟨c,h⟩
  have bad := h e
  rw [one,two] at bad
  split at bad <;> norm_num at bad

/-- Only the indicated instance of level one, with the additional
requirement of a proper inner truncation. Here sgn(2) = 1, and the
two empty blocks impose no support conditions. -/
def LevelOneTwo (g : Surreal.{u} → Surreal.{u}) (x y : Surreal.{u}) :=
  x ≠ 0 ∧ y ≠ 0 ∧ Pure a.{u} ∧ Pure b.{u} ∧ Ordinary a.{u} b ∧ a.{u} ≠ b ∧
  x = 0 + 1 * g a ∧ y = 0 + 2 * g b + 0 ∧
  Before 0 (1 * g a) ∧ Before 0 (2 * g b) ∧ Before (2 * g b) 0

theorem empty_support : active (0 : Surreal.{u}) = ∅ := by
  ext d
  rw [Set.mem_empty_iff_false,← nonzero_iff]
  have h := congrFun (coeff_add (0 : Surreal.{u}) 0) d
  rw [zero_add,Pi.add_apply] at h
  have eq : coeff (0 : Surreal.{u}) d = 0 := by linarith
  simp [eq]

theorem level_one (g : Surreal.{u} → Surreal.{u}) (pos : ∀ t, 0 < t → g t = 1) :
    LevelOneTwo g 1 2 ∧ ¬ Ordinary (1 : Surreal.{u}) 2 := by
  obtain ⟨pa,pb,cut,ne⟩ := inner_pair.{u}
  have p : (0 : Surreal.{u}) < a := (onto _).choose.pos
  have q : (0 : Surreal.{u}) < b := add_pos p (onto _).choose.pos
  refine ⟨⟨one_ne_zero,two_ne_zero,pa,pb,cut,ne,?_,?_,?_,?_,?_⟩,coeff_obstruction⟩
  · rw [pos _ p,one_mul,zero_add]
  · rw [pos _ q,mul_one,zero_add,add_zero]
  all_goals simp [Before,empty_support]

def sign (t : Surreal.{u}) : Surreal.{u} := if 0 < t then 1 else -1

theorem step_and_sign : LevelOneTwo step.{u} 1 2 ∧ LevelOneTwo sign.{u} 1 2 ∧
    ¬ Ordinary (1 : Surreal.{u}) 2 ∧ step (-1 : Surreal.{u}) ≠ sign (-1) := by
  have l := level_one step.{u} (fun _ h => if_neg (not_lt.mpr h.le))
  have r := level_one sign.{u} (fun _ h => if_pos h)
  refine ⟨l.1,r.1,l.2,?_⟩
  simp [step,sign,not_lt.mpr (zero_le_one : (0 : Surreal.{u}) ≤ 1)]

end Dissertation.Selectors
