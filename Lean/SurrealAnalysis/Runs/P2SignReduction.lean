import SurrealAnalysis.Trees.P2SignTree
import SurrealAnalysis.Pairs.ExponentValue

/-! Reduction on the active support. The exceptional deletion in B045
uses a weak prefix test *after* the extra minus is attached. -/
noncomputable section
universe u
namespace Dissertation.Phase2.Signs.Reduction
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 (supportScan nu power power_sym power_matches)
open Dissertation.B060 (length)
open Dissertation.B025 (Extends)
open Ordinal Order

variable {x : Surreal.{u}} {d e : Scale.{u}} {i : Ordinal.{u}}

theorem previous_iff (hd : d ∈ active x) (he : e ∈ active x) :
    previous x e d ↔ (supportScan x).before e = succ ((supportScan x).before d) := by
  let s := supportScan x
  constructor
  · intro h
    have l := s.step d e hd h.1.2
    apply le_antisymm _ (succ_le_iff.mpr l)
    apply le_of_not_gt
    intro lt
    obtain ⟨f,hf,q⟩ := s.full _ (lt.trans (s.inside _ he))
    have u : f.val < d.val := s.ordered d hd f hf ((lt_succ _).trans_eq q.symm)
    exact u.not_le (h.2 f ⟨hf,s.ordered f hf e he (q.trans_lt lt)⟩)
  · intro h
    have l : s.before d < s.before e := (lt_succ _).trans_eq h.symm
    refine ⟨⟨hd,s.ordered d hd e he l⟩,?_⟩
    intro f hf
    have p := s.step f e hf.1 hf.2
    exact le_of_not_gt fun lt => (s.step d f hd lt).not_le (lt_succ_iff.mp (p.trans_eq h))

theorem shared_iff :
    shared x e i ↔ ∃ f ∈ active x, e.val < f.val ∧
      ∀ j ≤ i, (word (power e)).sym j = (word (power f)).sym j := by
  simp only [shared,Scale.earlier,Word.Through,power_sym,and_assoc]

private theorem branch_test (m : e.exponent.sym i = 0) :
    d.exponent.branch e.exponent i ↔
      length (power d) = i ∧ Extends (child (power d) false) (power e) := by
  have len : length (power d) = d.exponent.len := (power_matches d).1
  have neg := (power_sym e i).trans m
  have lt : i < (word (power e)).len := by
    by_contra l
    rw [Word.sym,if_neg l] at neg
    contradiction
  have s : (word (power e)).plus i = false := by
    rw [Word.sym,if_pos lt] at neg
    split at neg <;> simp_all
  constructor
  · intro b
    have eq := len.trans b.1
    have a : length (child (power d) false) = succ i := by
      rw [length_child,eq,Ordinal.add_one_eq_succ]
    refine ⟨eq,a.trans_le (succ_le_iff.mpr lt),?_⟩
    intro j hj
    rcases (lt_succ_iff.mp (hj.trans_eq a)).eq_or_lt with g|g
    · rw [g,s,← eq,last_sign]
    have jlt := g.trans_eq eq.symm
    rw [child_sign _ _ _ jlt.le,if_pos jlt]
    have h := ((power_sym d j).trans (b.2 _ g)).trans (power_sym e j).symm
    rw [Word.sym,Word.sym,if_pos (show j < (word (power d)).len from jlt),
      if_pos (g.trans lt)] at h
    split_ifs at h <;> simp_all
  · rintro ⟨eq,p⟩
    refine ⟨len.symm.trans eq,?_⟩
    intro j hj
    have jlt := hj.trans_eq eq.symm
    have a := extends_trans (child_immediate (power d) false).1.1 p
    rw [← power_sym,← power_sym,Word.sym,Word.sym,
      if_pos (show j < (word (power d)).len from jlt),if_pos (hj.trans lt),a.2 _ jlt]

theorem exceptional_iff (he : e ∈ active x) (m : e.exponent.sym i = 0) :
    exceptional x e i ↔ ∃ d ∈ active x,
      (supportScan x).before e = succ ((supportScan x).before d) ∧
      ¬dyadic (coeff x d) ∧ length (power d) = i ∧
      Extends (child (power d) false) (power e) := by
  constructor
  · rintro ⟨d,p,h,b⟩
    exact ⟨d,p.1.1,(previous_iff p.1.1 he).mp p,h,(branch_test m).mp b⟩
  · rintro ⟨d,a,h,t,b⟩
    exact ⟨d,(previous_iff a he).mpr h,t,(branch_test m).mpr b⟩

def reducedValue (x : Surreal.{u}) (e : Scale.{u}) : Surreal.{u} :=
  realize ⟨(reduced x e).len,fun j => (reduced x e).plus j.val⟩

theorem reduced_length :
    length (reducedValue x e) = e.exponent.rank (keepSign x e) e.exponent.len :=
  length_realize _

theorem reduced_sign (h : i < length (reducedValue x e)) :
    (word (reducedValue x e)).plus i =
      e.exponent.plus (e.exponent.atPos (keepSign x e) i) :=
  realize_sign ⟨(reduced x e).len,fun j => (reduced x e).plus j.val⟩ i
    (h.trans_eq reduced_length)

/-- Every retained sign occurs, in its original order, in the new word. -/
def retainedIso (x : Surreal.{u}) (e : Scale.{u}) :
    Set.Iio (length (reducedValue x e)) ≃o
      {k : Ordinal.{u} // k < e.exponent.len ∧ keepSign x e k} where
  toFun i :=
    let h := (e.exponent.rank_iff (keepSign x e) e.exponent.len i).mp
      (i.property.trans_eq reduced_length)
    ⟨_,h,e.exponent.member _ _ h⟩
  invFun j := ⟨e.exponent.rank (keepSign x e) j.val,
    (Word.rank_strict j.property.2 j.property.1).trans_eq reduced_length.symm⟩
  left_inv i := by
    apply Subtype.ext
    apply (e.exponent.increasing (keepSign x e)).injective
    exact e.exponent.at_rank _ (fun _ => e.exponent.member _ _
      ((e.exponent.rank_iff (keepSign x e) _ i).mp (i.property.trans_eq reduced_length)))
  right_inv j := Subtype.ext (e.exponent.at_rank _ (fun _ => j.property.2))
  map_rel_iff' := by
    intro i j
    exact (e.exponent.increasing (keepSign x e)).le_iff_le

end Dissertation.Phase2.Signs.Reduction
