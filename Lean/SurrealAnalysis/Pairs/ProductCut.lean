import SurrealAnalysis.NormalForms.Support

/-! A shorter approximation to xy forces a pair of shorter approximations
to the factors. Only distance is used, not simplicity of an evaluated option. -/
noncomputable section
universe u
namespace Dissertation.B047
open SetTheory Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_eq_numericBirthday numericBirthdays)
variable {x y z : Surreal.{u}}

theorem earlierLeft {p : PGame.{u}} (hp : p.Numeric) (i : p.LeftMoves)
    (ep : p.birthday = length (Surreal.mk p hp)) :
    length (Surreal.mk _ (hp.moveLeft i)) < length (Surreal.mk p hp) :=
  (csInf_le' (s := numericBirthdays (Surreal.mk _ (hp.moveLeft i)))
    ⟨⟨_,hp.moveLeft i⟩,rfl,rfl⟩).trans_lt ((PGame.birthday_moveLeft_lt i).trans_eq ep)

theorem earlierRight {p : PGame.{u}} (hp : p.Numeric) (i : p.RightMoves)
    (ep : p.birthday = length (Surreal.mk p hp)) :
    length (Surreal.mk _ (hp.moveRight i)) < length (Surreal.mk p hp) :=
  (csInf_le' (s := numericBirthdays (Surreal.mk _ (hp.moveRight i)))
    ⟨⟨_,hp.moveRight i⟩,rfl,rfl⟩).trans_lt ((PGame.birthday_moveRight_lt i).trans_eq ep)

theorem lower_product (lt : z < x*y) (m : Minimal z (x*y) z) :
    ∃ a b, length a < length x ∧ length b < length y ∧
      z ≤ a*y + x*b - a*b ∧ (a < x ∧ b < y ∨ x < a ∧ y < b) := by
  obtain ⟨⟨p,hp⟩,rfl,ep⟩ := length_eq_numericBirthday x
  obtain ⟨⟨q,hq⟩,rfl,eq⟩ := length_eq_numericBirthday y
  obtain ⟨⟨r,hr⟩,rfl,er⟩ := length_eq_numericBirthday z
  change r < p*q at lt
  rcases (PGame.lt_iff_exists_le hr (hp.mul hq)).mp lt with ⟨i,hi⟩|⟨j,hj⟩
  · obtain ⟨⟨i,j⟩|⟨i,j⟩,rfl⟩ := PGame.toLeftMovesMul.surjective i
    · rw [PGame.mul_moveLeft_inl] at hi
      exact ⟨_,_,earlierLeft hp i ep,earlierLeft hq j eq,hi,
        .inl ⟨Surreal.mk_moveLeft_lt_mk hp i,Surreal.mk_moveLeft_lt_mk hq j⟩⟩
    · rw [PGame.mul_moveLeft_inr] at hi
      exact ⟨_,_,earlierRight hp i ep,earlierRight hq j eq,hi,
        .inr ⟨Surreal.mk_lt_mk_moveRight hp i,Surreal.mk_lt_mk_moveRight hq j⟩⟩
  · exact ((earlierRight hr j er).not_le
      (m.2.2 _ (Surreal.mk_lt_mk_moveRight hr j).le hj)).elim

theorem lower_distance (lt : z < x*y) (m : Minimal z (x*y) z) :
    ∃ a b, length a < length x ∧ length b < length y ∧
      |x-a| * |y-b| ≤ x*y-z := by
  obtain ⟨a,b,ha,hb,h,t⟩ := lower_product lt m
  refine ⟨a,b,ha,hb,?_⟩
  rcases t with ⟨u,v⟩|⟨u,v⟩
  · rw [abs_of_pos (sub_pos.mpr u),abs_of_pos (sub_pos.mpr v)]
    linarith
  · rw [abs_of_neg (sub_neg.mpr u),abs_of_neg (sub_neg.mpr v)]
    linarith

theorem product_distance (h : length z < length (x*y)) :
    ∃ a b, length a < length x ∧ length b < length y ∧
      |x-a| * |y-b| ≤ |x*y-z| := by
  have aux : ∀ {x y z : Surreal.{u}}, length z < length (x*y) → z ≤ x*y →
      ∃ a b, length a < length x ∧ length b < length y ∧
        |x-a| * |y-b| ≤ |x*y-z| := by
    intro x y z hz l
    obtain ⟨w,hw⟩ := separator l
    have lt := hw.2.1.lt_of_ne (fun e => (hz.trans_le
      (e ▸ hw.2.2 z le_rfl l : length (x*y) ≤ length z)).false)
    obtain ⟨a,b,ha,hb,q⟩ := lower_distance lt
      ⟨le_rfl,hw.2.1,fun t u v => hw.2.2 t (hw.1.trans u) v⟩
    exact ⟨a,b,ha,hb,q.trans ((sub_le_sub_left hw.1 _).trans (le_abs_self _))⟩
  rcases le_total z (x*y) with l|l
  · exact aux h l
  obtain ⟨a,b,ha,hb,q⟩ := aux (x := -x) (y := y) (z := -z)
    (by rw [neg_mul,Dissertation.B060.length_neg,Dissertation.B060.length_neg]; exact h)
    (by rw [neg_mul]; exact neg_le_neg l)
  refine ⟨-a,b,by simpa only [Dissertation.B060.length_neg] using ha,hb,?_⟩
  rw [neg_mul,neg_sub_neg,abs_sub_comm z,sub_eq_add_neg (-x),← neg_add,abs_neg] at q
  simpa only [sub_neg_eq_add] using q

end Dissertation.B047
