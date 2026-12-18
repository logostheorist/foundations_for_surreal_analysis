import SurrealAnalysis.Pairs.DyadicProduct
noncomputable section
universe u
namespace Dissertation.B046
open Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Dyadic
open Dissertation.B045.Scale Ordinal Order
open Dissertation.B060 (length length_zero)
variable {x y z : Surreal.{u}} {i : Ordinal.{u}}

theorem take_prefix (h : i ≤ length x) :
    ∃ y, length y = i ∧ (word y).Prefix (word x) := by
  obtain ⟨y,r,t⟩ := realise_prefix (word x) i h
  refine ⟨y,r,r.le.trans h,?_⟩
  intro j l
  have u := t j (l.trans_eq r)
  rw [Word.sym,Word.sym,if_pos l,if_pos (show j < (word x).len from (l.trans_eq r).trans_le h)] at u
  split_ifs at u <;> simp_all

theorem pref_strict (h : (word y).Prefix (word x)) (ne : y ≠ x) : length y < length x :=
  lt_of_le_of_ne h.1 (fun u => ne (prefix_unique h ⟨le_rfl,fun _ _ => rfl⟩ u))

theorem prefix_range (l : y ≤ x) (r : x ≤ z) (p : (word y).Prefix (word z)) :
    (word y).Prefix (word x) :=
  interval_prefix l r ⟨le_rfl,fun _ _ => rfl⟩ p

theorem translate_pref (g : Gap 1 z) (p : (word y).Prefix (word x)) (h : |y-x| < 1) :
    (word (z+y)).Prefix (word (z+x)) := by
  rcases le_total x y with l|l
  · exact g.translate (min_right p l) ((le_abs_self _).trans_lt h)
  have t := reverse_prefix (g.neg.translate (reverse (min_left p l))
    (by rw [neg_sub_neg];exact (le_abs_self _).trans_lt (by rwa [abs_sub_comm])))
  simpa only [← neg_add,neg_neg] using t

theorem nat_gap (n : ℕ) : Gap 1 (n : Surreal.{u}) := by
  simpa using (half_gap.{u} 0).nat n

theorem endpoints (n : ℕ) (a : 0 < x) (b : x < 1) :
    (word (n:Surreal.{u})).Prefix (word (n+x)) ∧
    (word ((n:Surreal.{u})+1)).Prefix (word (n+x)) := by
  constructor
  · apply (nat_gap n).to_prefix
    rw [add_sub_cancel_left,abs_of_pos a];exact b
  · apply (show Gap 1 ((n:Surreal.{u})+1) by simpa using nat_gap.{u} (n+1)).to_prefix
    rw [abs_lt]; constructor <;> linarith

theorem enclose (n : ℕ) (a : 0 < x) (b : x < 1)
    (p : (word y).Prefix (word (n+x))) (l : (n:Ordinal.{u}) ≤ length y) :
    n ≤ y ∧ y ≤ n+1 := by
  obtain ⟨u,_⟩ := endpoints n a b
  constructor
  · by_contra! t
    have f := min_left p (show y ≤ n+x by linarith)
    have w := f.2.2 n t.le (by linarith)
    have eq := prefix_unique p u (w.antisymm (by rw [(nat_word n).1]; exact l))
    exact t.ne eq
  · by_contra! t
    have f := min_right p (show n+x ≤ y by linarith)
    have w := f.2.2 (n+1) (by linarith) t.le
    obtain ⟨j,_,k⟩ := ordered t
    have low : length ((n:Surreal.{u})+1) ≤ j := by
      by_contra! g
      have c : constant ((n:Surreal.{u})+1) 2 := by simpa using (nat_word.{u} (n+1)).2
      rw [c _ g,Word.sym] at k
      split_ifs at k <;> omega
    rw [symbol,symbol,if_neg (not_lt.mpr low),if_neg (not_lt.mpr (w.trans low))] at k
    exact k.false
theorem shift_length (n : ℕ) (a : 0 ≤ x) (b : x ≤ 1) :
    length (n+x) = (n:Ordinal.{u}) + length x := by
  generalize ht : length x = t
  induction t using Ordinal.induction generalizing x with
  | h t ih =>
    subst t
    rcases a.eq_or_lt with rfl|a
    · rw [add_zero,length_zero,add_zero,(nat_word n).1]
    rcases b.eq_or_lt with rfl|b
    · rw [one_length,← Nat.cast_succ,← Nat.cast_succ,(nat_word _).1]
    have step : ∀ y : Surreal.{u}, 0 ≤ y → y ≤ 1 → length y < length x →
        length (n+y) = (n:Ordinal.{u}) + length y := fun y c d l => ih _ l c d rfl
    apply le_antisymm
    · by_contra! u
      obtain ⟨z,hz,p⟩ := take_prefix u.le
      obtain ⟨l,r⟩ := enclose n a b p ((le_add_right _ _).trans_eq hz.symm)
      let y := z - n
      have q := translate_pref (nat_gap n).neg p (by rw [abs_lt];constructor <;> linarith)
      rw [neg_add_cancel_left,← sub_eq_neg_add] at q
      have lt := pref_strict q (fun e => u.ne (by rw [← hz,show z = n+x by linarith]))
      have m := step y (by unfold y;linarith) (by unfold y;linarith) lt
      rw [show (n:Surreal.{u})+y = z by unfold y;abel,hz] at m
      exact (add_lt_add_left lt (n:Ordinal.{u})).ne m.symm
    · apply add_le_of_forall_add_lt
      · exact (Ordinal.zero_le _).trans_lt (pref_strict
          (min_prefix (.inl ⟨le_rfl,a.le,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩))
          a.ne)
      intro i l
      obtain ⟨y,r,p⟩ := take_prefix l.le
      have v := enclose 0 a b (y := y) (by simpa using p) (by simp)
      simp only [Nat.cast_zero,zero_add] at v
      have q := translate_pref (nat_gap n) p (by rw [abs_lt]; constructor <;> linarith [v.1,v.2])
      rw [← r,← step y v.1 v.2 (r.trans_lt l)]
      exact pref_strict q (fun h => (r.trans_lt l).ne (congrArg length (add_left_cancel h)))

theorem shift_sym (n : ℕ) (a : 0 < x) (b : x < 1) (h : i < length x) :
    (word (n+x)).sym (n+i) = (word x).sym i := by
  obtain ⟨y,r,p⟩ := take_prefix h.le
  have v := enclose 0 a b (y := y) (by simpa using p) (by simp)
  simp only [Nat.cast_zero,zero_add] at v
  have q := translate_pref (nat_gap n) p (by rw [abs_lt]; constructor <;> linarith [v.1,v.2])
  rw [← r,← shift_length n v.1 v.2]
  rcases lt_or_ge y x with l|l
  · rw [visible p l,visible q (add_lt_add_left l _)]
  have t := l.lt_of_ne (fun e => (r.trans_lt h).ne (congrArg length e.symm))
  rw [hidden p t,hidden q (add_lt_add_left t _)]

end Dissertation.B046
