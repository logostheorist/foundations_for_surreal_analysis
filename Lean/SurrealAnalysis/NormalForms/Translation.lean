import SurrealAnalysis.Runs.Branches

/-! Exact translation of prefix relations inside an additive scale.
Prefixes which escape that scale are deliberately not included. -/
noncomputable section
universe u
namespace Dissertation.B045
open Address
open Dissertation.B060 (length length_neg)
namespace Address
variable {a b x y z : Surreal.{u}}

theorem chain_prefix {a b c : Word.{u}} (l : a.Prefix b) (r : b.Prefix c) : a.Prefix c :=
  ⟨l.1.trans r.1,fun i hi => (l.2 i hi).trans (r.2 i (hi.trans_le l.1))⟩

theorem interval_prefix (l : a ≤ x) (r : x ≤ b) (h : (word z).Prefix (word a))
    (g : (word z).Prefix (word b)) : (word z).Prefix (word x) := by
  rcases l.eq_or_lt with e|lt
  · exact e ▸ h
  rcases r.eq_or_lt with e|gt
  · exact e.symm ▸ g
  have eq (k) (hk : k < (word z).len) : (word a).sym k = (word b).sym k := by
    simp only [Word.sym,if_pos (hk.trans_le h.1),if_pos (hk.trans_le g.1),← h.2 k hk,← g.2 k hk]
  have same (i) (hi : i < (word z).len) : (word a).sym i = (word x).sym i :=
    Word.convex (ordered lt) (ordered gt) (fun k hk => eq k (hk.trans_lt hi)) i le_rfl
  have len : (word z).len ≤ (word x).len := by
    by_contra! e
    exact Word.sign_ne_end (e.trans_le h.1) ((same _ e).trans (stop x))
  refine ⟨len,?_⟩
  intro i hi
  have t := same _ hi
  rw [Word.sym,Word.sym,if_pos (hi.trans_le h.1),if_pos (hi.trans_le len)] at t
  rw [h.2 _ hi]
  cases v : (word a).plus i <;> cases w : (word x).plus i <;> simp_all

theorem min_left (h : (word a).Prefix (word b)) (l : a ≤ b) : Minimal a b a :=
  ⟨le_rfl,l,fun _ u v => (interval_prefix u v ⟨le_rfl,fun _ _ => rfl⟩ h).1⟩
theorem min_right (h : (word b).Prefix (word a)) (l : a ≤ b) : Minimal a b b :=
  ⟨l,le_rfl,fun _ u v => (interval_prefix u v h ⟨le_rfl,fun _ _ => rfl⟩).1⟩

theorem reverse (h : Minimal x y z) : Minimal (-y) (-x) (-z) := by
  refine ⟨neg_le_neg h.2.1,neg_le_neg h.1,?_⟩
  intro t u v
  rw [length_neg,← length_neg t]
  exact h.2.2 _ (le_neg.mpr v) (neg_le.mp u)

theorem reverse_prefix (h : (word a).Prefix (word b)) : (word (-a)).Prefix (word (-b)) := by
  rcases le_total a b with t|t
  · exact min_prefix (.inr (reverse (min_left h t)))
  · exact min_prefix (.inl (reverse (min_right h t)))

theorem visible (h : (word a).Prefix (word b)) (l : a < b) :
    (word b).sym (length a) = 2 := by
  have lt : (word a).len < (word b).len :=
    lt_of_le_of_ne h.1 (fun e => l.ne (prefix_unique h ⟨le_rfl,fun _ _ => rfl⟩ e))
  have u := at_index (i := length a) (ordered l) (fun i hi => by
    simp only [Word.sym,if_pos (show i < (word a).len from hi),
      if_pos (hi.trans lt),h.2 _ hi])
  rw [stop] at u
  rw [Word.sym,if_pos (show length a < (word b).len from lt)] at u ⊢
  split_ifs at u ⊢ <;> omega

theorem hidden (h : (word a).Prefix (word b)) (l : b < a) :
    (word b).sym (length a) = 0 := by
  have lt : (word a).len < (word b).len :=
    lt_of_le_of_ne h.1 (fun e => l.ne.symm (prefix_unique h ⟨le_rfl,fun _ _ => rfl⟩ e))
  have u := at_index (i := length a) (ordered l) (fun i hi => by
    simp only [Word.sym,if_pos (show i < (word a).len from hi),
      if_pos (hi.trans lt),h.2 _ hi])
  rw [stop] at u
  rw [Word.sym,if_pos (show length a < (word b).len from lt)] at u ⊢
  split_ifs at u ⊢ <;> omega

end Address

namespace Ball
variable {H : Ball.{u}} {a b p : Surreal.{u}}

theorem translate_right (hp : H.Simple p) (ha : H.mem a) (hb : H.mem b)
    (h : Minimal b a a) : (word (p+a)).Prefix (word (p+b)) := by
  obtain ⟨z,hz⟩ := separator (add_le_add_left h.1 p)
  suffices z = p+a by rw [← this]; exact min_prefix (.inr
    ⟨hz.1,le_rfl,fun t l r => hz.2.2 t l (r.trans hz.2.1)⟩)
  rcases hz.2.1.eq_or_lt with e|l
  · exact e
  have m : Minimal z (p+a) z :=
    ⟨le_rfl,hz.2.1,fun t u v => hz.2.2 t (hz.1.trans u) v⟩
  rcases below_add l m with ⟨t,u,v,w⟩|⟨t,u,v,w⟩
  · have g := H.interval (x := p+b) (y := p+a) (z := t+a)
      (by rw [add_sub_add_left_eq_sub]; exact H.sub hb ha)
      (hz.1.trans w) (add_le_add_right v.le _)
    rw [add_sub_add_right_eq_sub] at g
    exact ((not_le_of_gt u) (hp _ g)).elim
  · exact ((not_le_of_gt u) (h.2.2 _ (le_of_add_le_add_left (hz.1.trans w)) v.le)).elim

theorem translate (hp : H.Simple p) (ha : H.mem a) (hb : H.mem b)
    (h : (word a).Prefix (word b)) : (word (p+a)).Prefix (word (p+b)) := by
  rcases le_total b a with l|l
  · exact translate_right hp ha hb (min_right h l)
  · have h' := translate_right (H.simple_neg hp) (H.neg ha) (H.neg hb) (reverse (min_left h l))
    simpa only [← neg_add,neg_neg] using reverse_prefix h'

theorem reflect (hp : H.Simple p) (ha : H.mem a) (hb : H.mem b)
    (h : (word (p+a)).Prefix (word (p+b))) : (word a).Prefix (word b) := by
  have one {s : Surreal.{u}} (hs : H.mem s) (g : (word s).Prefix (word a))
      (f : (word s).Prefix (word b)) (w : (word (p+a)).Prefix (word (p+s))) :
      (word a).Prefix (word b) := by
    have eq : p+a = p+s := prefix_unique w ⟨le_rfl,fun _ _ => rfl⟩
      (w.1.antisymm (translate hp hs ha g).1)
    rw [add_left_cancel eq]; exact f
  rcases le_total a b with l|l
  · obtain ⟨s,g⟩ := separator l
    exact one (by simpa using H.add (H.interval (H.sub ha hb) g.1 g.2.1) hb)
      (min_prefix (.inr ⟨g.1,le_rfl,fun t u v => g.2.2 _ u (v.trans g.2.1)⟩))
      (min_prefix (.inl ⟨le_rfl,g.2.1,fun t u v => g.2.2 _ (g.1.trans u) v⟩))
      (interval_prefix (add_le_add_left g.1 p) (add_le_add_left g.2.1 p)
        ⟨le_rfl,fun _ _ => rfl⟩ h)
  · obtain ⟨s,g⟩ := separator l
    exact one (by simpa using H.add (H.interval (H.sub hb ha) g.1 g.2.1) ha)
      (min_prefix (.inl ⟨le_rfl,g.2.1,fun t u v => g.2.2 _ (g.1.trans u) v⟩))
      (min_prefix (.inr ⟨g.1,le_rfl,fun t u v => g.2.2 _ u (v.trans g.2.1)⟩))
      (interval_prefix (add_le_add_left g.1 p) (add_le_add_left g.2.1 p)
        h ⟨le_rfl,fun _ _ => rfl⟩)

end Ball
end Dissertation.B045
