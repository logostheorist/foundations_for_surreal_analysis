import SurrealAnalysis.Runs.Contribution

/-! Simplicity of dyadic subdivisions. The closed interval is trimmed
at BOTH ends. This also works when the trim is infinitesimal. -/
noncomputable section
universe u
namespace Dissertation.B045
open SetTheory Address
open Dissertation.B060 (length length_eq_numericBirthday numericBirthdays length_neg)
variable {x y z : Surreal.{u}}

/-- A strict comparison with a double is witnessed on one of the two
sides by an earlier number. -/
theorem double_lt (h : x+x < z) :
    (∃ t, length t < length z ∧ x+x ≤ t ∧ t < z) ∨
    (∃ t, length t < length x ∧ x < t ∧ t+x ≤ z) := by
  obtain ⟨⟨p,hp⟩,rfl,ep⟩ := length_eq_numericBirthday x
  obtain ⟨⟨q,hq⟩,rfl,eq⟩ := length_eq_numericBirthday z
  change p+p < q at h
  rcases (PGame.lt_iff_exists_le (hp.add hp) hq).mp h with ⟨i,hi⟩|⟨j,hj⟩
  · let t := Surreal.mk _ (hq.moveLeft i)
    exact Or.inl ⟨t,(csInf_le' (s := numericBirthdays t) ⟨⟨_,hq.moveLeft i⟩,rfl,rfl⟩).trans_lt
      ((PGame.birthday_moveLeft_lt i).trans_eq eq),hi,Surreal.mk_moveLeft_lt_mk hq i⟩
  · obtain ⟨j,rfl⟩ := PGame.toRightMovesAdd.surjective j
    cases j with
    | inl i =>
      rw [PGame.add_moveRight_inl] at hj
      let t := Surreal.mk _ (hp.moveRight i)
      exact Or.inr ⟨t,(csInf_le' (s := numericBirthdays t) ⟨⟨_,hp.moveRight i⟩,rfl,rfl⟩).trans_lt
        ((PGame.birthday_moveRight_lt i).trans_eq ep),Surreal.mk_lt_mk_moveRight hp i,hj⟩
    | inr i =>
      rw [PGame.add_moveRight_inr] at hj
      let t := Surreal.mk _ (hp.moveRight i)
      refine Or.inr ⟨t,(csInf_le' (s := numericBirthdays t) ⟨⟨_,hp.moveRight i⟩,rfl,rfl⟩).trans_lt
        ((PGame.birthday_moveRight_lt i).trans_eq ep),Surreal.mk_lt_mk_moveRight hp i,?_⟩
      rw [add_comm]
      exact hj

theorem lt_double (h : z < x+x) :
    (∃ t, length t < length z ∧ z < t ∧ t ≤ x+x) ∨
    (∃ t, length t < length x ∧ t < x ∧ z ≤ t+x) := by
  rcases double_lt (x := -x) (z := -z) (by linarith) with
    ⟨t,ht,a,b⟩|⟨t,ht,a,b⟩
  · exact .inl ⟨-t,by simpa only [length_neg] using ht,by linarith,by linarith⟩
  · exact .inr ⟨-t,by simpa only [length_neg] using ht,by linarith,by linarith⟩

theorem bisect {a b m : Surreal.{u}} (ha : 0 < a) (hm : m+m = b)
    (p : Minimal a (b+b-a) b) (le : a+a ≤ b) :
    Minimal a (b-a) m := by
  obtain ⟨t,l,r,g⟩ := separator (show a ≤ b-a by linarith)
  have ht : t+t = b := by
    rcases lt_trichotomy (t+t) b with h|h|h
    · rcases double_lt h with ⟨v,hv,u,w⟩|⟨v,hv,u,w⟩
      · exact ((not_le_of_gt hv) (p.2.2 v (by linarith) (by linarith))).elim
      · exact ((not_le_of_gt hv) (g v (by linarith) (by linarith))).elim
    · exact h
    · rcases lt_double h with ⟨v,hv,u,w⟩|⟨v,hv,u,w⟩
      · exact ((not_le_of_gt hv) (p.2.2 v (by linarith) (by linarith))).elim
      · exact ((not_le_of_gt hv) (g v (by linarith) (by linarith))).elim
  have eq : t = m := by linarith
  rw [← eq]
  exact ⟨l,r,g⟩

namespace Scale
variable {e d : Scale.{u}} {i : Ordinal.{u}}

def part (d : Scale.{u}) (n : ℕ) := Surreal.powHalf n * d.val

theorem double_part (d : Scale.{u}) (n : ℕ) :
    d.part (n+1) + d.part (n+1) = d.part n := by
  rw [← two_mul,part,part,← mul_assoc,Surreal.double_powHalf_succ_eq_powHalf]

@[simp] theorem part_zero (d : Scale.{u}) : d.part 0 = d.val := by simp [part]

theorem part_pos (d : Scale.{u}) (n : ℕ) : 0 < d.part n := by
  induction n with
  | zero => simpa using d.pos
  | succ n ih => linarith only [ih,d.double_part n]

theorem part_dom (d : Scale.{u}) (n : ℕ) : Dom d.val (d.part n) := by
  induction n with
  | zero => simpa using Dom.refl d.val
  | succ n ih =>
    apply ih.trans
    exact ⟨2,by rw [Nat.cast_ofNat,abs_of_pos (d.part_pos _),abs_of_pos (d.part_pos _),
      two_mul,double_part]⟩

theorem small_part (d : Scale.{u}) (n : ℕ) : Dom (d.part n) d.val := by
  induction n with
  | zero => simpa using Dom.refl d.val
  | succ n ih =>
    apply Dom.trans _ ih
    apply Dom.of_le
    rw [abs_of_pos (d.part_pos _),abs_of_pos (d.part_pos _)]
    linarith only [d.part_pos (n+1),d.double_part n]

theorem part_interval (p : (word d.val).Prefix (word x)) (l : 0 < x)
    (g : d.strict.mem x) (n : ℕ) :
    Minimal x (d.part n + d.part n - x) (d.part n) := by
  have below (n : ℕ) : x+x < d.part n := by
    have t : ¬ Dom (d.part n) (x+x) :=
      fun h => (d.strict.add g g) ((d.part_dom n).trans h)
    have h := lt_of_not_ge (fun u => t (Dom.of_le u))
    rwa [abs_of_pos (d.part_pos _),abs_of_pos (add_pos l l)] at h
  induction n with
  | zero =>
    rw [part_zero]
    have a : x+x < d.val := by simpa using below 0
    refine ⟨by linarith,by linarith,?_⟩
    intro v u w
    rcases le_total v d.val with r|r
    · exact (min_right p (by linarith)).2.2 v u r
    · have vp := l.trans_le u
      exact d.first v vp ⟨2,by
        rw [Nat.cast_ofNat,abs_of_pos vp,abs_of_pos d.pos,two_mul]; linarith⟩
        (Dom.of_le (by rw [abs_of_pos vp,abs_of_pos d.pos]; exact r))
  | succ n ih =>
    rw [double_part]
    exact bisect l (double_part d n) ih (below n).le

theorem part_prefix (p : (word d.val).Prefix (word x))
    (l : 0 < x) (g : d.strict.mem x) (n : ℕ) : (word (d.part n)).Prefix (word x) := by
  have a := part_interval p l g n
  exact min_prefix (.inr ⟨a.1,le_rfl,fun _ u v => a.2.2 _ u (v.trans a.2.1)⟩)

end Scale
end Dissertation.B045
