import SurrealAnalysis.Pairs.Multiplication
import SurrealAnalysis.NormalForms.ScaleTree

noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_neg)
variable {e f d : Scale.{u}} {x y z : Surreal.{u}}

def power (e : Scale.{u}) := (realise_prefix e.exponent _ le_rfl).choose

theorem power_matches (e : Scale.{u}) : Matches e.exponent e.exponent.len (power e) :=
  (realise_prefix e.exponent _ le_rfl).choose_spec

theorem power_sym (e : Scale.{u}) (i) : (word (power e)).sym i = e.exponent.sym i := by
  rcases lt_or_ge i e.exponent.len with h|h
  · exact (power_matches e).2 _ h
  simp [Word.sym,word,(power_matches e).1,not_lt.mpr h]

theorem power_lt : power e < power f ↔ e.val < f.val := by
  rw [← Address.compare,← Scale.exponent_compare]
  simp only [Word.Below,power_sym]

theorem power_le : power e ≤ power f ↔ e.val ≤ f.val := by
  rw [← not_lt,← not_lt,power_lt]

theorem onto (x : Surreal.{u}) : ∃ e : Scale.{u}, power e = x := by
  obtain ⟨e,h⟩ := Scale.realise (word x) _ le_rfl
  refine ⟨e,(unique_prefix (word x) _ le_rfl).unique
    ⟨(power_matches e).1.trans h.1,fun i l => (power_sym e i).trans (h.2 i l)⟩
    ⟨rfl,fun _ _ => rfl⟩⟩

theorem lift_prefix (h : (word d.val).Prefix (word e.val)) :
    (word (power d)).Prefix (word (power e)) := by
  have m : Matches (word e.val) (length d.val) d.val := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp only [Word.sym,if_pos (show i < (word d.val).len from hi),
      if_pos (hi.trans_le h.1),h.2 _ hi]
  have t := Scale.exponent_branch m h.1
  have u : (word (power d)).len = (word e.val).rank e.atScale (length d.val) :=
    (power_matches d).1.trans t.1
  have v : (word (power d)).len ≤ (word (power e)).len :=
    u.le.trans (((word e.val).rank_mono e.atScale h.1).trans_eq (power_matches e).1.symm)
  refine ⟨v,?_⟩
  intro i hi
  have s := (power_sym d i).trans ((t.2 i (hi.trans_eq u)).trans (power_sym e i).symm)
  rw [Word.sym,Word.sym,if_pos hi,if_pos (hi.trans_le v)] at s
  split_ifs at s <;> simp_all

theorem shorter_scale (l : length (power d) < length (power e))
    (h : (word (power d)).Prefix (word (power e))) : length d.val < length e.val := by
  obtain ⟨f,t,u⟩ := e.has_branch (i := length (power d)) (l.trans_eq (power_matches e).1)
  have m : d.exponent.branch e.exponent (length (power d)) := by
    refine ⟨(power_matches d).1.symm,fun i hi => ?_⟩
    rw [← power_sym,← power_sym]
    simp only [Word.sym,if_pos (show i < (word (power d)).len from hi),
      if_pos (hi.trans_le h.1),h.2 i hi]
  rw [Scale.branch_unique m t]
  exact u

theorem lower_power (h : x < power e) (u : length x < length (power e)) :
    ∃ d : Scale.{u}, length d.val < length e.val ∧ x ≤ power d ∧ d.val < e.val := by
  obtain ⟨z,m⟩ := separator h.le
  obtain ⟨d,rfl⟩ := onto z
  have l := (m.2.2 _ le_rfl h.le).trans_lt u
  exact ⟨d,shorter_scale l (min_prefix (.inl
    ⟨le_rfl,m.2.1,fun _ a b => m.2.2 _ (m.1.trans a) b⟩)),m.1,
    power_lt.mp (m.2.1.lt_of_ne (fun eq => l.ne (congrArg length eq)))⟩

theorem upper_power (h : power e < x) (u : length x < length (power e)) :
    ∃ d : Scale.{u}, length d.val < length e.val ∧ power d ≤ x ∧ e.val < d.val := by
  obtain ⟨z,m⟩ := separator h.le
  obtain ⟨d,rfl⟩ := onto z
  have l := (m.2.2 _ h.le le_rfl).trans_lt u
  exact ⟨d,shorter_scale l (min_prefix (.inr
    ⟨m.1,le_rfl,fun _ a b => m.2.2 _ a (b.trans m.2.1)⟩)),m.2.1,
    power_lt.mp (m.1.lt_of_ne (fun eq => l.ne (congrArg length eq.symm)))⟩

end Dissertation.B047
