import SurrealAnalysis.Pairs.Marks

/-! Place each fresh minus-run start at the first day of its stretch.
The sole exceptional deletion is assigned the first day of the term. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address
open Dissertation.B060 (length)
variable {e d f : Scale.{u}} {x : Surreal.{u}} {i j k l : Ordinal.{u}}

def stamp (x : Surreal.{u}) (e d : Scale.{u}) := by
  classical
  exact if keepSign x e d.exponent.len then sInf {k | visit x e d.exponent.len k}
    else length (head x e)

theorem Fresh.date (p : Fresh x e d) (a : keepSign x e d.exponent.len) :
    visit x e d.exponent.len (stamp x e d) := by
  classical
  rw [stamp,if_pos a]
  exact csInf_mem (show Set.Nonempty {k | visit x e d.exponent.len k} from
    visit.exists p.1 p.2.1.2.lt a)

theorem Fresh.bounds (p : Fresh x e d) :
    length (head x e) ≤ stamp x e d ∧ stamp x e d < length (unitPoint x e) := by
  classical
  by_cases a : keepSign x e d.exponent.len
  · have q := visit.info p.1 (p.date a)
    exact ⟨q.1.le,q.2.1⟩
  · rw [stamp,if_neg a]
    exact ⟨le_rfl,(starts p.1).1⟩

theorem Fresh.order (p : Fresh x e d) (q : Fresh x e f) (u : d.exponent.len < f.exponent.len) :
    stamp x e d < stamp x e f := by
  have k : keepSign x e f.exponent.len := by
    by_contra a
    have g := (q.deleted a).1
    exact (not_lt_of_ge (p.le g.1)) (nested_down p.2.1 q.2.1 u)
  by_cases a : keepSign x e d.exponent.len
  · exact visit.order p.1 (p.date a) (q.date k) u
  · rw [stamp,if_neg a]
    exact (visit.info q.1 (q.date k)).1

theorem Fresh.ordered (p : Fresh x e d) (q : Fresh x e f) (u : stamp x e d < stamp x e f) :
    d.exponent.len < f.exponent.len := by
  rcases lt_trichotomy d.exponent.len f.exponent.len with v|v|v
  · exact v
  · have b := p.2.1.1
    rw [v] at b
    have eq := branch_unique b q.2.1.1
    subst d
    exact (lt_irrefl _ u).elim
  · exact (u.asymm (q.order p v)).elim

theorem first_minus (h : e ∈ active x) (a : visit x e i k) (b : visit x e j l)
    (previousMinus : ∃ t < i, e.exponent.sym t = 0 ∧ keepSign x e t)
    (p : e.exponent.sym i = 2) (q : e.exponent.sym j = 0) (u : k < l) :
    ∃ d, Fresh x e d ∧ k < stamp x e d ∧ stamp x e d ≤ l := by
  have ij : i < j := lt_of_not_ge fun r => by
    rcases r.eq_or_lt with r|r
    · rw [r,p] at q; contradiction
    · exact u.asymm (visit.order h b a r)
  let S := {m | i < m ∧ e.exponent.sym m = 0}
  have hn : S.Nonempty := ⟨j,ij,q⟩
  let m := sInf S
  obtain ⟨r,s⟩ := (show i < m ∧ e.exponent.sym m = 0 from csInf_mem hn)
  have mj : m ≤ j := csInf_le' (s := S) ⟨ij,q⟩
  have mt := mj.trans_lt b.1
  have g : Down e m := by
    refine ⟨s,?_⟩
    intro t ht
    rcases le_or_gt t i with v|v
    · exact ⟨i,v,r,p⟩
    refine ⟨t,le_rfl,ht,?_⟩
    have neg : e.exponent.sym t ≠ 0 :=
      fun z => (not_le_of_gt ht) (csInf_le' (s := S) ⟨v,z⟩)
    rw [Word.sym,if_pos (ht.trans mt)] at neg ⊢
    split_ifs at neg ⊢ <;> omega
  obtain ⟨d,f,_⟩ := has_branch e mt
  have keep : keepSign x e m := by
    obtain ⟨t,lt,sg,ks⟩ := previousMinus
    exact by_contra fun z => deleted_initial z t (lt.trans r) sg ks
  have t : Fresh x e d := ⟨h,⟨by rw [f.1]; exact f,by rw [f.1]; exact g⟩,
    by rw [f.1]; exact (keep s).1⟩
  have z := t.date (by rw [f.1]; exact keep)
  rw [f.1] at z
  refine ⟨d,t,visit.order h a z r,?_⟩
  rcases mj.eq_or_lt with v|v
  · classical
    rw [stamp,f.1,v,if_pos (visit.keep h b)]
    exact csInf_le' b
  · exact (visit.order h z b v).le

end Dissertation.B045.Scale
