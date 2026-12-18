import SurrealAnalysis.Runs.Survival

/-! The displacement of every intermediate prefix is a prefix of the
individual term. For displacements outside the term's weak ball one
must use that the head is itself an ancestor of the intermediate prefix. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length length_neg)

namespace Address
variable {p r s t a b z : Surreal.{u}}

theorem above_add (lt : a+b < z) (h : Minimal (a+b) z z) :
    (∃ t, length t < length a ∧ a < t ∧ t+b ≤ z) ∨
    (∃ t, length t < length b ∧ b < t ∧ a+t ≤ z) := by
  have m := reverse h
  rw [neg_add] at m
  rcases below_add (by linarith : -z < -a + -b) m with ⟨v,u,l,g⟩|⟨v,u,l,g⟩
  · exact .inl ⟨-v,by simpa only [length_neg] using u,by linarith,by linarith⟩
  · exact .inr ⟨-v,by simpa only [length_neg] using u,by linarith,by linarith⟩

theorem translate_inside (a : (word p).Prefix (word (p+r)))
    (b : (word s).Prefix (word r)) (hs : 0 ≤ s) (hr : s ≤ r) :
    (word (p+s)).Prefix (word (p+r)) := by
  obtain ⟨z,m⟩ := separator (add_le_add_left hr p)
  have eq : p+s = z := by
    rcases m.1.eq_or_lt with h|h
    · exact h
    have u : Minimal (p+s) z z := ⟨m.1,le_rfl,fun _ l g => m.2.2 _ l (g.trans m.2.1)⟩
    rcases above_add h u with ⟨v,f,l,g⟩|⟨v,f,l,g⟩
    · exact ((not_le_of_gt f) ((min_left a (by linarith)).2.2 v l.le
        (by linarith only [hs,g,m.2.1]))).elim
    · exact ((not_le_of_gt f) ((min_left b hr).2.2 v l.le
        (by linarith only [g,m.2.1]))).elim
  exact min_prefix (.inl ⟨le_rfl,add_le_add_left hr p,
    fun _ l g => (congrArg length eq).le.trans (m.2.2 _ l g)⟩)

theorem reflect_upper (a : (word p).Prefix (word (p+r)))
    (b : (word (p+r)).Prefix (word (p+t))) (ht : 0 ≤ t) (hr : t ≤ r) :
    (word r).Prefix (word t) := by
  obtain ⟨s,m⟩ := separator hr
  have h : (word s).Prefix (word r) :=
    min_prefix (.inl ⟨le_rfl,m.2.1,fun _ u v => m.2.2 _ (m.1.trans u) v⟩)
  have u := translate_inside a h (ht.trans m.1) m.2.1
  have e : s = r := m.2.1.eq_or_lt.resolve_right fun l =>
    (not_lt_of_ge (add_le_add_left m.1 p)) (prefix_lt u b (add_lt_add_left l _))
  exact min_prefix (.inr ⟨hr,le_rfl,by rw [e] at m; exact m.2.2⟩)

theorem same_side (a : (word p).Prefix (word (p+r)))
    (b : (word (p+r)).Prefix (word (p+t))) (hn : r ≠ 0) :
    0 < r ↔ 0 < t := by
  constructor
  · intro h
    exact (lt_add_iff_pos_right _).mp (prefix_lt a b (lt_add_of_pos_right p h))
  · intro h
    exact (lt_or_gt_of_ne hn).resolve_left fun l =>
      (lt_add_of_pos_right p h).asymm (prefix_gt a b (add_lt_of_neg_right _ l))

theorem reflect_positive {H : Ball.{u}} (hp : H.Simple p) (sm : H.mem t)
    (a : (word p).Prefix (word (p+r))) (b : (word (p+r)).Prefix (word (p+t)))
    (ht : 0 < t) (hr : 0 < r) : (word r).Prefix (word t) := by
  rcases le_total t r with l|l
  · exact reflect_upper a b ht.le l
  · exact Ball.reflect hp (H.smaller (by rw [abs_of_pos hr,abs_of_pos ht]; exact l) sm) sm b

theorem reflect_magnitude {H : Ball.{u}} (hp : H.Simple p) (sm : H.mem t)
    (a : (word p).Prefix (word (p+r))) (b : (word (p+r)).Prefix (word (p+t)))
    (hn : r ≠ 0) : (word |r|).Prefix (word |t|) := by
  have sg := same_side a b hn
  rcases lt_or_gt_of_ne hn with l|l
  · have v := le_of_not_gt (mt sg.mpr (not_lt.mpr l.le))
    have u : t < 0 := v.lt_of_ne fun eq => by
      rw [eq,add_zero] at b
      exact (lt_irrefl _ (prefix_gt a b (add_lt_of_neg_right _ l)))
    rw [abs_of_neg l,abs_of_neg u]
    apply reflect_positive (H.simple_neg hp) (H.neg sm) _ _ (neg_pos.mpr u) (neg_pos.mpr l)
    · simpa only [neg_add] using reverse_prefix a
    · simpa only [neg_add] using reverse_prefix b
  · rw [abs_of_pos l,abs_of_pos (sg.mp l)]
    exact reflect_positive hp sm a b (sg.mp l) l

end Address
namespace Scale
variable {d e : Scale.{u}} {x y t : Surreal.{u}}

theorem displacement (g : Between x e y) (ne : y ≠ head x e) :
    (word |y-head x e|).Prefix (word |term x e|) := by
  apply reflect_magnitude (e.weak.simple x) (size_of_term x e)
  · change (word (head x e)).Prefix (word (head x e + _))
    rw [add_sub_cancel]
    exact g.1
  · change (word (head x e + _)).Prefix (word (head x e + _))
    rw [add_sub_cancel,finish]
    exact g.2
  · exact sub_ne_zero.mpr ne

end Scale
end Dissertation.B045
