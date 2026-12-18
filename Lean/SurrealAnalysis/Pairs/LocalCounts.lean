import SurrealAnalysis.Pairs.Flat

noncomputable section
universe u
namespace Dissertation.B045
open Address Ordinal Order
open Dissertation.B060 (length)
variable {x y z : Surreal.{u}} {i j : Ordinal.{u}}

theorem Solid.flat (g : Solid y z) (p : (word z).Prefix (word x)) :
    (word x).flat (word x).marker (length y) (length z) := by
  apply Word.uniform.flat_marker _ g.1.1 p.1
  have f (i) (a : length y ≤ i) (b : i < length z) :
      (word x).sym i = if y < z then 2 else 0 := by
    obtain ⟨t,rfl,q⟩ := day _ b.le
    obtain ⟨s,u⟩ := g.2.2 _ (common_prefix g.1 q a) q
    have ne : t ≠ z := fun eq => b.ne (congrArg length eq)
    split
    next h => exact visible (chain_prefix q p) (prefix_lt q p (lt_of_le_of_ne (s h) ne))
    next h => exact hidden (chain_prefix q p) (prefix_gt q p
      (lt_of_le_of_ne (u (lt_of_le_of_ne (le_of_not_gt h) g.2.1.symm)) ne.symm))
  exact fun _ _ l r v => (f _ l (r.trans v)).trans (f _ (l.trans r.le) v).symm

theorem Path.flat (g : Path y z) (p : (word z).Prefix (word x)) :
    (word x).flat (word x).marker (length y) (length z) := by
  induction g with
  | initial => rfl
  | step _ h ih => exact (ih (chain_prefix h.1 p)).trans (h.flat p)

namespace Scale
variable {e d f : Scale.{u}}

theorem tail_flat (h : e ∈ active x) (u : j < length (e.strict.trunc x))
    (l : length (unitPoint x e) ≤ j) :
    (word x).flat (word x).marker (length (unitPoint x e)) j := by
  by_cases c : dyadic (coeff x e)
  · exact ((dyadic_tail h c).flat (e.strict.trunc_prefix _)).sub le_rfl l u.le
  obtain ⟨a,_,p,_,r,_,_,_,v,_⟩ := nondyadic_tail h c u
  exact (p.flat (chain_prefix r (e.strict.trunc_prefix _))).sub le_rfl l v.le

theorem gap_mono (h : e ∈ active x) (l : length (head x e) < i)
    (r : j ≤ length (unitPoint x e)) (ij : i ≤ j)
    (gap : ∀ d, Fresh x e d → i ≤ stamp x e d → stamp x e d < j → False) :
    (word x).flat (word x).marker i j := by
  let A : ℕ := if 0 < term x e then 0 else 2
  let B : ℕ := if 0 < term x e then 2 else 0
  have v : j ≤ (word x).len := r.trans ((unit_at h).1.2.1.trans (e.strict.shorter x))
  have info (a) (la : i ≤ a) (ra : a < j) :
      ∃ t, visit x e t a ∧ (word x).sym a = signAt x e t :=
    let ⟨t,u⟩ := visit.full h (l.trans_le la) (ra.trans_le r)
    ⟨t,u,(visit.info h u).2.2⟩
  have signs (a) (_la : i ≤ a) (_ra : a < j) (t) (w : visit x e t a) :
      ((word x).sym a = A → e.exponent.sym t = 0) ∧
      ((word x).sym a = B → e.exponent.sym t = 2) := by
    rw [(visit.info h w).2.2,signAt]
    unfold A B
    rcases Word.colors _ _ w.1 with q|q <;> rw [q] <;> split <;> decide
  apply Word.no_triple ij A B _ _ (fun _ _ _ a b m => m.flat_marker a (b.trans v))
  rotate_left
  · intro a b c la ab bc rc sa sb sc
    obtain ⟨t,u,_⟩ := info a la (ab.trans (bc.trans rc))
    obtain ⟨m,w,_⟩ := info b (la.trans ab.le) (bc.trans rc)
    obtain ⟨n,z,_⟩ := info c (la.trans (ab.trans bc).le) rc
    have st := (signs _ la (ab.trans (bc.trans rc)) _ u).1 sa
    have sm := (signs _ (la.trans ab.le) (bc.trans rc) _ w).2 sb
    have sn := (signs _ (la.trans (ab.trans bc).le) rc _ z).1 sc
    have tm : t < m := by
      rcases lt_trichotomy t m with q|q|q
      · exact q
      · rw [q,sm] at st; contradiction
      · exact (ab.asymm (visit.order h w u q)).elim
    obtain ⟨d,p,q,g⟩ := first_minus h w z ⟨t,tm,st,visit.keep h u⟩ sm sn bc
    exact gap d p (la.trans (ab.trans q).le) (g.trans_lt rc)
  · intro k _ t
    unfold A B
    split
    · exact Word.colors _ _ (t.trans_le v)
    · exact (Word.colors _ _ (t.trans_le v)).symm

theorem separated_stamps (a : Fresh x e d) (b : Fresh x e f)
    (l : length (head x e) < stamp x e d) (p : stamp x e d < stamp x e f)
    (m : (word x).uniform (stamp x e d) (succ (stamp x e f))) : False := by
  have u : keepSign x e d.exponent.len := by
    by_contra g
    rw [stamp,if_neg g] at l; exact lt_irrefl _ l
  have v : keepSign x e f.exponent.len := by
    by_contra g
    unfold stamp at p; rw [if_neg g] at p; exact l.asymm p
  obtain ⟨t,r,s,g⟩ := b.2.1.2.2 _ (a.ordered b p)
  have q := lt_of_le_of_ne r (by intro eq; rw [← eq,a.2.1.2.1] at g; contradiction)
  obtain ⟨k,w⟩ := visit.exists a.1 (s.trans b.2.1.2.lt) (fun h => by rw [g] at h; contradiction)
  have e' := m _ _ le_rfl (visit.order a.1 (a.date u) w q)
    ((visit.order a.1 w (b.date v) s).trans (lt_succ _))
  rw [(visit.info a.1 (a.date u)).2.2,(visit.info a.1 w).2.2,signAt,signAt,a.2.1.2.1,g] at e'
  split at e' <;> contradiction

end Scale
end Dissertation.B045
