import SurrealAnalysis.Trees.Signs
import SurrealAnalysis.Ranks.AdditiveRank
import Mathlib.SetTheory.Surreal.Dyadic

/-! Additive truncations of the surreal quotient. The earliest element of a
coset of a convex subgroup is the truncation above the corresponding cut.
No Hahn representation, normal form or sign formula is assumed. -/
noncomputable section
universe u
namespace Dissertation.B045
open SetTheory Ordinal
open Dissertation.B060 (length length_eq_numericBirthday numericBirthdays length_zero length_neg)

namespace Address

variable {a b x y z : Surreal.{u}}

/-- If y is the earliest number between itself and x, the sign word of y
is a prefix of that of x. Either endpoint can be the earlier one. -/
theorem min_prefix (h : Minimal y x y ∨ Minimal x y y) :
    (word y).Prefix (word x) := by
  refine ⟨?_,?_⟩
  · rcases h with h|h
    · exact h.2.2 x h.2.1 le_rfl
    · exact h.2.2 x le_rfl h.1
  intro i hi
  have e : Plus x i ↔ Plus y i := by
    rcases h with h|h
    · exact (before h hi).symm
    · exact before h hi
  classical
  simp [word,e]

theorem prefix_unique (hx : (word x).Prefix (word z)) (hy : (word y).Prefix (word z))
    (he : length x = length y) : x = y := by
  have eq (j) : (word x).sym j = (word y).sym j := by
    by_cases hj : j < (word x).len
    · have hk : j < (word y).len := hj.trans_eq he
      simp only [Word.sym, if_pos hj, if_pos hk, hx.2 _ hj, hy.2 _ hk]
    · have hk : ¬j < (word y).len := fun e => hj (e.trans_eq he.symm)
      simp only [Word.sym, if_neg hj, if_neg hk]
  rcases lt_trichotomy x y with l|e|l
  · obtain ⟨i,_,h⟩ := ordered l
    exact (h.ne (eq i)).elim
  · exact e
  · obtain ⟨i,_,h⟩ := ordered l
    exact (h.ne (eq i).symm).elim

/-- A lower endpoint simpler than a sum must be covered by a recursive
left option. Requiring minimality on the interval is essential. -/
theorem below_add (lt : z < a+b) (h : Minimal z (a+b) z) :
    (∃ t, length t < length a ∧ t < a ∧ z ≤ t+b) ∨
    (∃ t, length t < length b ∧ t < b ∧ z ≤ a+t) := by
  obtain ⟨⟨p,hp⟩,rfl,ep⟩ := length_eq_numericBirthday a
  obtain ⟨⟨q,hq⟩,rfl,eq⟩ := length_eq_numericBirthday b
  obtain ⟨⟨r,hr⟩,rfl,er⟩ := length_eq_numericBirthday z
  change r < p+q at lt
  rcases (PGame.lt_iff_exists_le hr (hp.add hq)).mp lt with ⟨i,hi⟩|⟨j,hj⟩
  · obtain ⟨i,rfl⟩ := PGame.toLeftMovesAdd.surjective i
    cases i with
    | inl i =>
      rw [PGame.add_moveLeft_inl] at hi
      let t := Surreal.mk _ (hp.moveLeft i)
      exact Or.inl ⟨t,(csInf_le' (s := numericBirthdays t) ⟨⟨_,hp.moveLeft i⟩,rfl,rfl⟩).trans_lt
        ((PGame.birthday_moveLeft_lt i).trans_eq ep),Surreal.mk_moveLeft_lt_mk hp i,hi⟩
    | inr i =>
      rw [PGame.add_moveLeft_inr] at hi
      let t := Surreal.mk _ (hq.moveLeft i)
      exact Or.inr ⟨t,(csInf_le' (s := numericBirthdays t) ⟨⟨_,hq.moveLeft i⟩,rfl,rfl⟩).trans_lt
        ((PGame.birthday_moveLeft_lt i).trans_eq eq),Surreal.mk_moveLeft_lt_mk hq i,hi⟩
  · let t := Surreal.mk _ (hr.moveRight j)
    have hlt := (csInf_le' (s := numericBirthdays t) ⟨⟨_,hr.moveRight j⟩,rfl,rfl⟩).trans_lt
      ((PGame.birthday_moveRight_lt j).trans_eq er)
    exact ((not_le_of_gt hlt) (h.2.2 t (Surreal.mk_lt_mk_moveRight hr j).le hj)).elim

end Address

/-- Convex additive subgroup described by an absolute-value predicate. -/
structure Ball where
  mem : Surreal.{u} → Prop
  zero : mem 0
  smaller : ∀ {x y}, |x| ≤ |y| → mem y → mem x
  add : ∀ {x y}, mem x → mem y → mem (x+y)

namespace Ball
open Address
variable (H : Ball.{u}) {a b x y z : Surreal.{u}}

theorem neg (hx : H.mem x) : H.mem (-x) := H.smaller (abs_neg x).le hx
theorem sub (hx : H.mem x) (hy : H.mem y) : H.mem (x-y) := by
  rw [sub_eq_add_neg]
  exact H.add hx (H.neg hy)

theorem symm (h : H.mem (x-y)) : H.mem (y-x) := H.smaller (abs_sub_comm y x).le h

theorem trans (h : H.mem (x-y)) (g : H.mem (y-z)) : H.mem (x-z) := by
  simpa only [sub_add_sub_cancel] using H.add h g

theorem interval (h : H.mem (x-y)) (l : x ≤ z) (r : z ≤ y) : H.mem (z-y) := by
  apply H.smaller _ h
  rw [abs_of_nonpos (sub_nonpos.mpr r),abs_of_nonpos (sub_nonpos.mpr (l.trans r))]
  exact neg_le_neg (sub_le_sub_right l y)

def Simple (x : Surreal.{u}) := ∀ y, H.mem (y-x) → length x ≤ length y

theorem simple_neg (h : H.Simple x) : H.Simple (-x) := by
  intro y hy
  rw [length_neg,← length_neg y]
  apply h
  rw [sub_neg_eq_add] at hy
  simpa [neg_add,sub_eq_add_neg,add_comm] using H.neg hy

theorem simple_sum_lower (ha : H.Simple a) (hb : H.Simple b)
    (h : Minimal z (a+b) z) (hz : H.mem (z-(a+b))) : z = a+b := by
  rcases h.2.1.eq_or_lt with e|l
  · exact e
  rcases below_add l h with ⟨t,lt,u,v⟩ | ⟨t,lt,u,v⟩
  · have e := H.interval hz v (add_le_add_right u.le b)
    rw [add_sub_add_right_eq_sub] at e
    exact ((not_le_of_gt lt) (ha _ e)).elim
  · have e := H.interval hz v (add_le_add_left u.le a)
    rw [add_sub_add_left_eq_sub] at e
    exact ((not_le_of_gt lt) (hb _ e)).elim

theorem simple_sum (ha : H.Simple a) (hb : H.Simple b) : H.Simple (a+b) := by
  intro y h
  rcases le_total y (a+b) with l|l
  · obtain ⟨z,hz⟩ := separator l
    have m : Minimal z (a+b) z :=
      ⟨le_rfl,hz.2.1,fun t u v => hz.2.2 t (hz.1.trans u) v⟩
    rw [← H.simple_sum_lower ha hb m (H.interval h hz.1 hz.2.1)]
    exact hz.2.2 _ le_rfl l
  · have h' : H.mem (-y - (-a + -b)) := by
      rw [← neg_add,neg_sub_neg]
      exact H.symm h
    have l' : -y ≤ -a + -b := by simpa only [neg_add] using neg_le_neg l
    obtain ⟨z,hz⟩ := separator l'
    have m : Minimal z (-a + -b) z :=
      ⟨le_rfl,hz.2.1,fun t u v => hz.2.2 t (hz.1.trans u) v⟩
    have hle := hz.2.2 _ le_rfl l'
    rw [H.simple_sum_lower (H.simple_neg ha) (H.simple_neg hb) m
      (H.interval h' hz.1 hz.2.1),← neg_add,length_neg,length_neg] at hle
    exact hle

theorem exists_trunc (x : Surreal.{u}) : ∃ t, H.mem (t-x) ∧ H.Simple t := by
  let s := length '' {t | H.mem (t-x)}
  have hn : s.Nonempty := ⟨_,x,by simpa using H.zero,rfl⟩
  obtain ⟨t,ht,l⟩ := csInf_mem hn
  exact ⟨t,ht,fun y hy => l.trans_le (csInf_le' (s := s) ⟨y,H.trans hy ht,rfl⟩)⟩

def trunc (x : Surreal.{u}) := (H.exists_trunc x).choose

theorem close (x : Surreal.{u}) : H.mem (H.trunc x-x) := (H.exists_trunc x).choose_spec.1
theorem simple (x : Surreal.{u}) : H.Simple (H.trunc x) := (H.exists_trunc x).choose_spec.2
theorem shorter (x : Surreal.{u}) : length (H.trunc x) ≤ length x :=
  H.simple x _ (H.symm (H.close x))

theorem initial (ha : H.Simple a) (h : H.mem (a-x)) :
    (word a).Prefix (word x) := by
  apply min_prefix
  rcases le_total a x with l|l
  · exact .inl ⟨le_rfl,l,fun t u v => ha t
      (H.trans (H.interval h u v) (H.symm h))⟩
  · exact .inr ⟨l,le_rfl,fun t u v => ha t (H.interval (H.symm h) u v)⟩

theorem trunc_prefix (x : Surreal.{u}) : (word (H.trunc x)).Prefix (word x) :=
  H.initial (H.simple x) (H.close x)

theorem unique (ha : H.Simple a) (h : H.mem (a-x)) : H.trunc x = a := by
  have e := H.trans (H.close x) (H.symm h)
  exact prefix_unique (H.trunc_prefix x) (H.initial ha h)
    (le_antisymm (H.simple x _ (H.symm e)) (ha _ e))

theorem trunc_add (x y : Surreal.{u}) : H.trunc (x+y) = H.trunc x + H.trunc y := by
  apply H.unique (H.simple_sum (H.simple x) (H.simple y))
  rw [add_sub_add_comm]
  exact H.add (H.close x) (H.close y)

theorem trunc_eq (h : H.mem (x-y)) : H.trunc x = H.trunc y :=
  H.unique (H.simple y) (H.trans (H.close y) (H.symm h))

theorem trunc_zero (h : H.mem x) : H.trunc x = 0 :=
  H.unique (fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _)
    (by rw [_root_.zero_sub]; exact H.neg h)

theorem nested {K : Ball.{u}} (le : ∀ z, H.mem z → K.mem z) (x : Surreal.{u}) :
    (word (K.trunc x)).Prefix (word (H.trunc x)) := by
  rw [← K.trunc_eq (le _ (H.close x))]
  exact K.trunc_prefix _

end Ball
end Dissertation.B045
