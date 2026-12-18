import SurrealAnalysis.Pairs.RankInterval

noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal Order
open scoped NaturalOps
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {e : Scale.{u}} {i k : Ordinal.{u}}

theorem Appended.visits (a : Appended x y e) (l : length x < i) (r : i < length y) :
    ∃ j, visit y e j i :=
  visit.full a.mem (by rwa [a.start]) (by rwa [a.last])

theorem Appended.at_visit (a : Appended x y e) {j} (g : visit y e j i) :
    length x < i ∧ i < length y ∧
    (word y).sym i = if x < y then e.exponent.sym j else 2-e.exponent.sym j := by
  have u := visit.info a.mem g
  have eq : term y e = y-x := by
    change e.strict.trunc y - head y e = _
    rw [a.start,a.stop]
  simpa only [a.start,a.last,signAt,eq,sub_pos] using u

def short (e : Scale.{u}) (k : Ordinal.{u}) :=
  e.exponent.len = k ∧ ∀ i < k, e.exponent.sym i = 2

theorem short_exists (k : Ordinal.{u}) : ∃ e, short e k := by
  obtain ⟨e,g⟩ := realise ⟨k,fun _ => true⟩ k le_rfl
  exact ⟨e,g.1,fun i h => (g.2 _ h).trans (by simp [Word.sym,h])⟩

theorem short.level (h : short e k) : atLevel e k :=
  ⟨h.2,by rw [Word.end_at h.1]; decide⟩

def constant (x : Surreal.{u}) (n : ℕ) := ∀ i < length x, (word x).sym i = n

theorem constant.le_one {n} (h : constant x n) : phi x ≤ 1 := by
  rw [phi,← Word.rank_count]
  by_contra! l
  have a := ((word x).rank_iff _ _ _).mp l
  have b := (word x).increasing (word x).marker (show (0:Ordinal.{u}) < 1 from zero_lt_one)
  obtain ⟨k,_,s,d⟩ := ((word x).member _ _ a).1 _ b
  have q := (h k (s.trans a)).trans (h _ a).symm
  rw [Word.sym,Word.sym,if_pos (s.trans a),if_pos a] at q
  split_ifs at q <;> simp_all

theorem constant.append {n} (g : constant x n) (a : Appended x y e)
    (b : short e k) (u : (if x < y then 2 else 0) = n) : constant y n := by
  intro i h
  rcases lt_trichotomy i (length x) with l|rfl|l
  · have t := g i l
    rw [Word.sym,if_pos (show i < (word x).len from l),a.pref.2 _ l] at t
    rwa [Word.sym,if_pos (show i < (word y).len from h)]
  · exact a.sign.trans u
  obtain ⟨j,r⟩ := a.visits l h
  rw [(a.at_visit r).2.2,b.2 _ (r.1.trans_eq b.1)]
  exact u

theorem stripes_actual (n : ℕ) (k : Ordinal.{u}) :
    ∃ x y : Surreal.{u}, high x k ∧ high y k ∧ constant x 2 ∧ constant y 0 ∧
      Ends (x+y) ∧ (n:Ordinal.{u}) ≤ phi (x+y) := by
  induction n generalizing k with
  | zero =>
    refine ⟨0,0,high.zero _,high.zero _,?_,?_,by rw [zero_add]; exact Ends.zero,?_⟩
    · simp [constant,Dissertation.B060.length_zero]
    · simp [constant,Dissertation.B060.length_zero]
    · rw [Nat.cast_zero]; exact Ordinal.zero_le _
  | succ n ih =>
    obtain ⟨x,y,a,b,c,d,g,r⟩ := ih (succ (succ k))
    obtain ⟨e,p⟩ := short_exists (succ k)
    obtain ⟨f,q⟩ := short_exists k
    obtain ⟨ax,hx⟩ := append a p.level (y := e.val) (.inl rfl)
    obtain ⟨by',hy⟩ := append (b.mono (le_succ _)) q.level (y := -f.val) (.inr rfl)
    have pp := lt_add_of_pos_right x e.pos
    have nn := add_lt_of_neg_right y (neg_neg_of_pos f.pos)
    refine ⟨_,_,hx.mono (le_succ _),hy,c.append ax p (by rw [if_pos pp]),
      d.append by' q (by rw [if_neg (not_lt.mpr nn.le)]),?_⟩
    rw [add_add_add_comm,← add_assoc (x+y)]
    obtain ⟨u,s⟩ := append (a.add b) p.level (y := e.val) (.inl rfl)
    obtain ⟨v,_⟩ := append s q.level (y := -f.val) (.inr rfl)
    let z := x+y+e.val
    let w := z + -f.val
    have m : (word w).sym (length (x+y)) = 2 := visible
      (chain_prefix u.pref v.pref) (prefix_lt u.pref v.pref (lt_add_of_pos_right _ e.pos))
    have t : (word w).sym (length z) = 0 := hidden v.pref
      (add_lt_of_neg_right _ (neg_neg_of_pos f.pos))
    constructor
    · intro i hi
      rcases le_or_gt i (length z) with l|l
      · exact ⟨_,l,v.lt,t⟩
      obtain ⟨j,o⟩ := v.visits l hi
      refine ⟨i,le_rfl,hi,?_⟩
      rw [(v.at_visit o).2.2,q.2 _ (o.1.trans_eq q.1),
        if_neg (not_lt.mpr (add_lt_of_neg_right _ (neg_neg_of_pos f.pos)).le)]
    · obtain ⟨j,l,r',a'⟩ := Word.marker_between v.lt u.lt m t
      have t' := Word.rank_strict (w := word w) a' (r'.trans_lt v.lt)
      have h' := g.rank (chain_prefix u.pref v.pref)
      rw [phi,← Word.rank_count,Nat.cast_succ]
      exact succ_le_of_lt ((r.trans_eq h'.symm).trans_lt
        (((word w).rank_mono _ l.le).trans_lt t'))

theorem least : IsLeast {xi | Uniform phi.{u} xi} omega0 := by
  refine ⟨fun x y => (strict_bound x y).le.trans (add_le_nadd _ _),?_⟩
  intro t h
  by_contra! ht
  obtain ⟨n,rfl⟩ := lt_omega0.mp ht
  obtain ⟨x,y,_,_,c,d,_,r⟩ := stripes_actual.{u} (n+3) 0
  have u := (r.trans (h x y)).trans (nadd_le_nadd (nadd_le_nadd c.le_one d.le_one) le_rfl)
  rw [nadd_nat,nadd_one,← Ordinal.add_one_eq_succ] at u
  have z : n+3 ≤ 1+1+n := by exact_mod_cast u
  omega

end Dissertation.B045.Scale
