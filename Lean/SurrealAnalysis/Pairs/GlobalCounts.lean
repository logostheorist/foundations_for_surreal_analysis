import SurrealAnalysis.NormalForms.Scan

noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal Order
open Dissertation.B060 (length)
variable {x : Surreal.{u}} {e d : Scale.{u}} {i j k : Ordinal.{u}}

theorem next_term (h : e ∈ active x) (l : length (e.strict.trunc x) < length x) :
    ∃ d ∈ active x, previous x d e ∧ length (head x d) = length (e.strict.trunc x) := by
  obtain ⟨d,g,r,p⟩ := next_scale (show e.strict.trunc x ≠ x from fun q => l.ne (congrArg length q))
  refine ⟨d,g,⟨⟨h,r⟩,?_⟩,congrArg length p⟩
  intro f a
  by_contra! u
  have t := ((grows a.1).trans_le (ordered a.2 x)).trans_eq (congrArg length p)
  exact (not_le_of_gt t) (ordered u x)

theorem local_gap (h : e ∈ active x) (u : length (head x e) ≤ i)
    (v : j ≤ length (e.strict.trunc x)) (l : i ≤ j)
    (g : ∀ k, i ≤ k → k < j → ¬marked x k) :
    (word x).flat (word x).marker i j := by
  rcases l.eq_or_lt with z|z
  · rw [z]; rfl
  have a : marked x (length (unitPoint x e)) := ⟨.term e 0,e,rfl,terminal_zero h⟩
  rcases le_or_gt j (length (unitPoint x e)) with r|r
  · refine ((word x).flat_step _ (z.trans_le (v.trans (e.strict.shorter x)))).trans
      (gap_mono h (u.trans_lt (lt_succ i)) r (succ_le_of_lt z) ?_)
    intro d t k p
    exact g _ ((le_succ _).trans k) p ⟨.start d,e,t,rfl⟩
  have w := lt_of_not_ge (fun t => g _ t r a)
  by_cases c : dyadic (coeff x e)
  · exact ((dyadic_tail h c).flat (e.strict.trunc_prefix _)).sub w.le z.le v
  rcases v.eq_or_lt with t|t
  · obtain ⟨k,q,m,s⟩ := cofinal_marks h c (z.trans_eq t)
    obtain ⟨n,f⟩ := endMark.index h (i := k) (.inr ⟨w.trans q,m,c,s⟩)
    exact (g k q.le (m.trans_eq t.symm) ⟨.term e n,e,rfl,f⟩).elim
  · exact (tail_flat h t (w.trans z).le).sub w.le z.le le_rfl

theorem global_gap (x : Surreal.{u}) (i j) (l : i ≤ j) (v : j ≤ (word x).len)
    (g : ∀ k, i ≤ k → k < j → ¬marked x k) :
    (word x).flat (word x).marker i j := by
  rcases l.eq_or_lt with rfl|z
  · rfl
  obtain ⟨e,r,_⟩ := coverage x (z.trans_le v)
  rcases le_or_gt j (length (e.strict.trunc x)) with t|t
  · exact local_gap r.active r.1 t z.le g
  obtain ⟨d,h,_,p⟩ := next_term r.active (t.trans_le v)
  have u := local_gap r.active r.1 le_rfl r.2.le (fun _ b w => g _ b (w.trans t))
  have m : j ≤ length (d.strict.trunc x) := by
    by_contra! bad
    exact g _ (r.2.le.trans (p.ge.trans (starts h).1.le)) ((unit_at h).1.2.1.trans_lt bad)
      ⟨.term d 0,d,rfl,terminal_zero h⟩
  exact u.trans (local_gap h p.le m t.le (fun _ q => g _ (r.2.le.trans q)))

theorem marked_inside (l : length (head x e) < i) (r : i < length (e.strict.trunc x))
    (m : marked x i) : (∃ d, Fresh x e d ∧ stamp x e d = i) ∨ endMark x e i := by
  obtain ⟨a,f,p⟩ := m
  have q : f = e := by
    rcases lt_trichotomy f.val e.val with u|u|u
    · exact ((not_le_of_gt r) ((ordered u x).trans p.bounds.2.1)).elim
    · exact ext_val u
    · exact ((not_le_of_gt l) (p.bounds.2.2.1.trans (ordered u x))).elim
  subst f
  cases a with
  | start d => exact .inl ⟨d,p⟩
  | term d n => obtain ⟨rfl,t⟩ := p; exact .inr t.2.1

theorem local_uniform (h : e ∈ active x) (u : length (head x e) ≤ i)
    (v : j ≤ length (e.strict.trunc x)) (l : i ≤ j)
    (m : (word x).uniform i j) :
    (word x).flat (marked x) i j := by
  rcases l.eq_or_lt with z|z
  · rw [z]; rfl
  have w : j ≤ (word x).len := v.trans (e.strict.shorter x)
  have b := (unit_at h).1.2.1
  let p := max (succ i) (min j (length (unitPoint x e)))
  have pj : p ≤ j := max_le (succ_le_of_lt z) (min_le_left _ _)
  have ip : succ i ≤ p := le_max_left _ _
  refine ((word x).flat_step _ (z.trans_le w)).trans
    ((Word.flat_single ip (pj.trans w) ?_).trans ?_)
  · intro a c g t r A C
    have la := u.trans_lt ((lt_succ _).trans_le g)
    have lc := la.trans t
    have k : c < length (unitPoint x e) := by
      rcases lt_max_iff.mp r with y|y
      · exact ((not_le_of_gt y) (g.trans t.le)).elim
      · exact y.trans_le (min_le_right _ _)
    rcases marked_inside la ((t.trans k).trans_le b) A with ⟨d,q,rfl⟩|y
    · rcases marked_inside lc (k.trans_le b) C with ⟨f,s,rfl⟩|y
      · exact separated_stamps q s la t (fun _ _ o a c =>
          m _ _ ((le_succ _).trans (g.trans o)) a ((lt_succ_iff.mp c).trans_lt (r.trans_le pj)))
      · exact (not_le_of_gt k) (endMark.bounds h y).1
    · exact (not_le_of_gt (t.trans k)) (endMark.bounds h y).1
  · rcases pj.eq_or_lt with eq|r
    · rw [eq]; rfl
    have a : length (unitPoint x e) ≤ p :=
      le_of_not_gt fun t => (not_le_of_gt (lt_min r t)) (le_max_right _ _)
    refine ((word x).flat_step _ (r.trans_le w)).trans
      (Word.flat_single (succ_le_of_lt r) w ?_)
    intro k b' l t s _K B
    have lk := a.trans_lt ((lt_succ _).trans_le l)
    have aux (k) (u : length (unitPoint x e) < k) (r : k < j) (g : marked x k) :
        (word x).marker k := by
      rcases marked_inside ((starts h).1.trans u) (r.trans_le v) g with ⟨d,q,rfl⟩|eq|q
      · exact (u.asymm q.bounds.2).elim
      · exact (u.ne eq.symm).elim
      · exact q.2.2.2
    obtain ⟨c,d,g,n⟩ := (aux b' (lk.trans t) s B).1 _ t
    have q := m c b' (((le_succ _).trans ip).trans (((le_succ _).trans l).trans d)) g s
    rw [Word.sym,Word.sym,if_pos (g.trans (s.trans_le w)),if_pos (s.trans_le w)] at q
    cases f : (word x).plus c <;> cases z : (word x).plus b' <;> simp [f,z] at q n

theorem uniform_from_head (h : e ∈ active x) (u : length (head x e) ≤ j)
    (v : j ≤ length x) (m : (word x).uniform (length (head x e)) j) :
    (word x).flat (marked x) (length (head x e)) j := by
  suffices aux : ∀ n : Ordinal.{u}, ∀ e ∈ active x, e.exponent.len = n →
      length (head x e) ≤ j → (word x).uniform (length (head x e)) j →
      (word x).flat (marked x) (length (head x e)) j from aux _ e h rfl u m
  intro n
  induction n using Ordinal.induction with
  | h n ih =>
    intro f hf eq l g
    rcases le_or_gt j (length (f.strict.trunc x)) with r|r
    · exact local_uniform hf le_rfl r l g
    obtain ⟨d,a,p,w⟩ := next_term hf (r.trans_le v)
    have s := grows hf
    have lt : length (head x d) < j := w.trans_lt r
    have t : length (head x f) ≤ length (head x d) := s.le.trans_eq w.symm
    have q : (word x).uniform (length (head x d)) j :=
      fun _ _ m => g _ _ (t.trans m)
    have b := local_uniform hf le_rfl w.le t
      (fun _ _ k u z => g _ _ k u (z.trans lt))
    apply b.trans
    rcases le_or_gt j (length (d.strict.trunc x)) with k|k
    · exact local_uniform a le_rfl k lt.le q
    have mf : monochrome x f := fun _ y =>
      g.eq y.1 (y.2.trans r) le_rfl (s.trans r)
    have md : monochrome x d := fun _ y =>
      q.eq y.1 (y.2.trans k) le_rfl lt
    exact ih _ ((mono_step a p mf md).shorter.trans_eq eq) d a rfl lt.le q

theorem global_uniform (l : i ≤ j) (v : j ≤ (word x).len) (m : (word x).uniform i j) :
    (word x).flat (marked x) i j := by
  rcases l.eq_or_lt with rfl|z
  · rfl
  obtain ⟨e,r,_⟩ := coverage x (z.trans_le v)
  rcases le_or_gt j (length (e.strict.trunc x)) with t|t
  · exact local_uniform r.active r.1 t z.le m
  obtain ⟨d,h,_,p⟩ := next_term r.active (t.trans_le v)
  have w := r.2.trans_eq p.symm
  have g := p.trans_lt t
  exact (local_uniform r.active r.1 p.le w.le
    (fun _ _ k u l => m _ _ k u (l.trans g))).trans
    (uniform_from_head h g.le v (fun _ _ k => m _ _ (w.le.trans k)))

theorem marker_gap (x : Surreal.{u}) (i j) (l : i ≤ j) (v : j ≤ (word x).len)
    (g : ∀ k, i ≤ k → k < j → ¬(word x).marker k) :
    (word x).flat (marked x) i j := by
  refine Word.no_triple l 0 2 (fun _ _ r => Word.colors _ _ (r.trans_le v)) ?_
    (fun _ _ _ u r => global_uniform u (r.trans v))
  intro a b c la ab bc rc _ sb sc
  obtain ⟨k,h,t,p⟩ := Word.marker_between (rc.trans_le v) bc sb sc
  exact g _ (la.trans (ab.trans h).le) (t.trans_lt rc) p

theorem count_eq (x : Surreal.{u}) : infPart (size x) = infPart (phi x) := by
  rw [size_inf,phi,← Word.rank_count]
  exact le_antisymm (Word.compare_ranks _ _ _ (marker_gap x) le_rfl)
    (Word.compare_ranks _ _ _ (global_gap x) le_rfl)

open scoped NaturalOps

theorem infinite (x y : Surreal.{u}) :
    infPart (phi (x+y)) ≤ infPart (phi x) ♯ infPart (phi y) := by
  rw [← count_eq,← count_eq,← count_eq,← inf_nadd]
  exact inf_mono (size_add x y)

theorem strict_bound (x y : Surreal.{u}) :
    phi (x+y) < (phi x ♯ phi y) + omega0 :=
  (equivalent _ _ _).mp (infinite x y)

theorem separated_bound (x y : Surreal.{u}) (h : separated (phi x) (phi y)) :
    phi (x+y) < phi x + phi y + omega0 :=
  Dissertation.B045.separated_bound h (infinite x y)

end Dissertation.B045.Scale
