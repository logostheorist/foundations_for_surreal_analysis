import SurrealAnalysis.Pairs.LocalCounts

/-! Terminal marks. The first one is at the unit cut. In a nondyadic
tail subsequent marks are enumerated by the actual pair markers. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal Order
open Dissertation.B060 (length)
variable {x : Surreal.{u}} {e : Scale.{u}} {i j : Ordinal.{u}}

def endMark (x : Surreal.{u}) (e : Scale.{u}) (i : Ordinal.{u}) :=
  i = length (unitPoint x e) ∨ (length (unitPoint x e) < i ∧
    i < length (e.strict.trunc x) ∧ ¬ dyadic (coeff x e) ∧ (word x).marker i)

def terminal (x : Surreal.{u}) (e : Scale.{u}) (n : ℕ) (i : Ordinal.{u}) :=
  e ∈ active x ∧ endMark x e i ∧ (word x).rank (endMark x e) i = n

theorem endMark.bounds (h : e ∈ active x) (t : endMark x e i) :
    length (unitPoint x e) ≤ i ∧ i ≤ length (e.strict.trunc x) := by
  rcases t with rfl|g
  · exact ⟨le_rfl,(unit_at h).1.2.1⟩
  · exact ⟨g.1.le,g.2.1.le⟩

theorem terminal_zero (h : e ∈ active x) : terminal x e 0 (length (unitPoint x e)) := by
  refine ⟨h,.inl rfl,?_⟩
  rw [Nat.cast_zero,← Word.rank_zero (word x) (endMark x e)]
  exact (Word.rank_same (Ordinal.zero_le _) ((unit_at h).1.2.1.trans (e.strict.shorter x))
    (fun _ _ r p => (not_le_of_gt r) (endMark.bounds h p).1)).symm

theorem endMark.index (h : e ∈ active x) (a : endMark x e i) :
    ∃ n, terminal x e n i := by
  rcases a with rfl|a
  · exact ⟨0,terminal_zero h⟩
  have z := tail_flat h a.2.1 a.1.le
  have m := Word.flat_of_gap (word x) (word x).marker (endMark x e)
    (fun _ _ l r f => Word.flat_single l r (by
      intro u v b g t p q
      rcases q with q|q
      · exact (not_le_of_gt g) (q.le.trans (endMark.bounds h p).1)
      exact f v (b.trans g.le) t q.2.2.2)) a.1.le (a.2.1.le.trans (e.strict.shorter x)) z
  obtain ⟨n,r⟩ := Dissertation.B045.split ((word x).rank (endMark x e) i)
  rw [← show _ = _ from m,(terminal_zero h).2.2,Nat.cast_zero,
    show infPart (0:Ordinal.{u}) = 0 by simp [infPart],zero_add] at r
  exact ⟨n,h,.inr a,r.symm⟩

theorem cofinal_marks (h : e ∈ active x) (c : ¬dyadic (coeff x e))
    (l : i < length (e.strict.trunc x)) :
    ∃ j, i < j ∧ j < length (e.strict.trunc x) ∧ (word x).marker j := by
  obtain ⟨a,_,_,_,p,_,v,_,r,_⟩ := nondyadic_tail h c l
  have u : length a < length (e.strict.trunc x) :=
    lt_of_le_of_ne p.1 (fun e => v.ne (prefix_unique p ⟨le_rfl,fun _ _ => rfl⟩ e))
  obtain ⟨_,b,_,_,_,q,_,w,_,s⟩ := nondyadic_tail h c u
  have t : length b < length (e.strict.trunc x) :=
    lt_of_le_of_ne q.1 (fun e => w.ne.symm (prefix_unique q ⟨le_rfl,fun _ _ => rfl⟩ e))
  have f := e.strict.trunc_prefix x
  obtain ⟨j,g,m,n⟩ := Word.marker_between (t.trans_le f.1) s
    (visible (chain_prefix p f) (prefix_lt p f v))
    (hidden (chain_prefix q f) (prefix_gt q f w))
  exact ⟨j,r.trans g,m.trans_lt t,n⟩

theorem endMark.strict (h : e ∈ active x) (c : ¬dyadic (coeff x e))
    (a : endMark x e i) : i < length (e.strict.trunc x) := by
  rcases a with rfl|a
  · refine lt_of_le_of_ne (unit_at h).1.2.1 ?_
    intro eq
    obtain ⟨z,_,p,_,r,_,v,_,_,_⟩ := nondyadic_tail h c (grows h)
    exact v.ne (prefix_unique r ⟨le_rfl,fun _ _ => rfl⟩
      (r.1.antisymm (eq.ge.trans p.prefix.1)))
  · exact a.2.1

theorem terminal_iff (n : ℕ) :
    (∃ i, terminal x e n i) ↔ e ∈ active x ∧ (n = 0 ∨ ¬dyadic (coeff x e)) := by
  constructor
  · rintro ⟨i,h,t,g⟩
    refine ⟨h,?_⟩
    rcases t with rfl|t
    · exact .inl (by exact_mod_cast (g.symm.trans (terminal_zero h).2.2))
    · exact .inr t.2.2.1
  rintro ⟨h,rfl|c⟩
  · exact ⟨_,terminal_zero h⟩
  induction n with
  | zero => exact ⟨_,terminal_zero h⟩
  | succ n ih =>
    obtain ⟨i,_,t,a⟩ := ih
    obtain ⟨j,r,l,p⟩ := cofinal_marks h c (endMark.strict h c t)
    have u : endMark x e j := .inr ⟨(endMark.bounds h t).1.trans_lt r,l,c,p⟩
    have v := Word.rank_strict (w := word x) t r
    rw [a] at v
    have lt : ((n+1:ℕ):Ordinal.{u}) < (word x).rank (endMark x e) (word x).len := by
      rw [Nat.cast_succ]
      exact (succ_le_of_lt v).trans_lt (Word.rank_strict u (l.trans_le (e.strict.shorter x)))
    have m := (word x).member _ _ (((word x).rank_iff _ _ _).mp lt)
    exact ⟨_,h,m,((word x).increasing _).injective ((word x).at_rank _ (fun _ => m))⟩

end Dissertation.B045.Scale
