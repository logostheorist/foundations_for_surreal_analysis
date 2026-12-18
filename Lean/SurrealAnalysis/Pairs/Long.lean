import SurrealAnalysis.Pairs.FiniteSharp

/-! Alternating exponent tails and exact evaluation of a long atom. -/
noncomputable section
universe u
namespace Dissertation.B045.Scale
open Address Ordinal Order
open Dissertation.B060 (length)
variable {x y : Surreal.{u}} {e : Scale.{u}} {i j k t a b : Ordinal.{u}}

def slot (k a : Ordinal.{u}) := k + 2*a

theorem slot_inc (k : Ordinal.{u}) : StrictMono (slot k) :=
  fun _ _ g => add_lt_add_left (Ordinal.mul_lt_mul_of_pos_left g (by exact_mod_cast (by decide : (0:ℕ) < 2) : (0:Ordinal.{u}) < 2)) _

theorem slot_gap (g : a < b) : succ (slot k a) < slot k b := by
  refine lt_of_lt_of_le ?_ ((slot_inc k).monotone (succ_le_of_lt g))
  rw [slot,slot,Ordinal.mul_succ,← add_assoc]
  exact add_lt_add_left (by exact_mod_cast (by decide : (1:ℕ) < 2) : (1:Ordinal.{u}) < 2) _

theorem slot_cofinal (h : IsLimit t) (r : i < slot k t) :
    ∃ a < t, i < slot k a := by
  obtain ⟨b,l,g⟩ := (lt_add_of_limit (isLimit_mul (by exact_mod_cast (by decide : (0:ℕ) < 2) : (0:Ordinal.{u}) < 2) h)).mp r
  obtain ⟨a,u,v⟩ := (lt_mul_of_limit h).mp l
  exact ⟨a,u,g.trans (add_lt_add_left v _)⟩

structure Long (e : Scale.{u}) (k t : Ordinal.{u}) : Prop where
  lim : IsLimit t
  len : e.exponent.len = slot k t
  minus : ∀ i < e.exponent.len, e.exponent.sym i = 0 ↔ ∃ a < t, slot k a = i

theorem long_exists (k : Ordinal.{u}) (h : IsLimit t) : ∃ e, Long e k t := by
  classical
  let w : Word.{u} := ⟨slot k t,fun i => decide (¬∃ a < t, slot k a = i)⟩
  obtain ⟨e,g⟩ := realise w w.len le_rfl
  refine ⟨e,h,g.1,?_⟩
  intro i l
  have u := l.trans_eq g.1
  rw [g.2 i u]
  simp only [Word.sym,if_pos u,w,decide_eq_true_eq]
  split <;> simp_all

theorem Long.level (h : Long e k t) : atLevel e k := by
  have q : slot k 0 = k := by simp [slot]
  have l := (slot_inc k h.lim.pos).trans_eq h.len.symm
  rw [q] at l
  refine ⟨fun i hi => (Word.colors _ _ (hi.trans l)).resolve_left ?_,?_⟩
  rotate_left
  · rw [(h.minus k l).mpr ⟨0,h.lim.pos,q⟩]; decide
  · intro g
    obtain ⟨a,_,r⟩ := (h.minus _ (hi.trans l)).mp g
    exact (not_le_of_gt hi) ((le_add_right k _).trans_eq r)

theorem Long.skip (h : Long e k t) (l : a < b) (r : b < t) :
    e.exponent.sym (succ (slot k a)) = 2 := by
  have u := (slot_gap (k := k) l).trans ((slot_inc k r).trans_eq h.len.symm)
  apply (Word.colors _ _ u).resolve_left
  intro g
  obtain ⟨c,_,v⟩ := (h.minus _ u).mp g
  rcases le_or_gt c a with p|p
  · exact (not_le_of_gt (lt_succ _)) (v.ge.trans ((slot_inc k).monotone p))
  · exact (slot_gap p).ne v.symm

def firstDay (y : Surreal.{u}) (e : Scale.{u}) (m : Ordinal.{u}) :=
  sInf {i | visit y e m i}

theorem Appended.first (g : Appended x y e) (l : i < e.exponent.len) :
    visit y e i (firstDay y e i) :=
  csInf_mem (show {k | visit y e i k}.Nonempty from visit.exists g.mem l (g.keep _))

theorem Long.ends (h : Long e k t) (g : Appended x y e) (p : x < y) : Ends y := by
  intro i l
  have v : ∃ a < t, i < firstDay y e (slot k a) := by
    rcases le_or_gt i (length x) with u|u
    · exact ⟨0,h.lim.pos,u.trans_lt
        (g.at_visit (g.first ((slot_inc k h.lim.pos).trans_eq h.len.symm))).1⟩
    obtain ⟨j,w⟩ := g.visits u l
    obtain ⟨a,r,b⟩ := slot_cofinal h.lim (w.1.trans_eq h.len)
    exact ⟨a,r,visit.order g.mem w (g.first ((slot_inc k r).trans_eq h.len.symm)) b⟩
  obtain ⟨a,r,b⟩ := v
  have u := (slot_inc k r).trans_eq h.len.symm
  have f := g.at_visit (g.first u)
  exact ⟨_,b.le,f.2.1,by rw [f.2.2,if_pos p,(h.minus _ u).mpr ⟨a,r,rfl⟩]⟩

theorem Long.marker (h : Long e k t) (g : Appended x y e) (p : x < y) (r : a < t) :
    (word y).marker (firstDay y e (slot k a)) := by
  have lt := (slot_inc k r).trans_eq h.len.symm
  let m := firstDay y e (slot k a)
  have z := g.first lt
  obtain ⟨l,u,v⟩ := g.at_visit z
  have sg : (word y).sym m = 0 := by rw [v,if_pos p,(h.minus _ lt).mpr ⟨a,r,rfl⟩]
  have n : (word y).plus m = false := by
    rw [Word.sym,if_pos (show m < (word y).len from u)] at sg
    cases a : (word y).plus m <;> simp [a] at sg ⊢
  refine ⟨?_,.inl n⟩
  intro j b
  have plus (s) (lt : s < m) (w : (word y).sym s = 2) : (word y).plus s ≠ (word y).plus m := by
    rw [Word.sym,if_pos (show s < (word y).len from lt.trans u)] at w
    intro t
    rw [t,n] at w
    contradiction
  rcases le_or_gt j (length x) with d|d
  · exact ⟨_,d,l,plus _ l (by rw [g.sign,if_pos p])⟩
  obtain ⟨q,w⟩ := g.visits d (b.trans u)
  rcases Word.colors _ _ w.1 with c|c
  · obtain ⟨a',_,eq⟩ := (h.minus _ w.1).mp c
    subst q
    have ab : a' < a := by
      rcases lt_trichotomy a' a with t|t|t
      · exact t
      · subst a'
        exact ((not_le_of_gt b) (csInf_le' (s := {i | visit y e (slot k a) i}) w)).elim
      · exact (b.asymm (visit.order g.mem z w (slot_inc k t))).elim
    have skip := (slot_gap (k := k) ab)
    have f := g.first (skip.trans lt)
    have b' := visit.order g.mem f z skip
    exact ⟨_,(visit.order g.mem w f (lt_succ _)).le,b',plus _ b'
      (by rw [(g.at_visit f).2.2,if_pos p,h.skip ab r])⟩
  · exact ⟨_,le_rfl,b,plus _ b (by rw [(g.at_visit w).2.2,if_pos p,c])⟩

theorem Long.all_markers (h : Long e k t) (g : Appended x y e) (p : x < y)
    (l : length x ≤ i) (r : i < length y) (m : (word y).marker i) :
    ∃ a < t, firstDay y e (slot k a) = i := by
  have s : (word y).plus i = false := by
    rcases m.2 with q|q
    · exact q
    obtain ⟨j,u,b,v⟩ := h.ends g p _ r
    rw [Word.sym,if_pos (show j < (word y).len from b),q j u b] at v
    contradiction
  have neg : (word y).sym i = 0 := by rw [Word.sym,if_pos (show i < (word y).len from r),s]; rfl
  have z : length x < i := lt_of_le_of_ne l (by
    rintro rfl; rw [g.sign,if_pos p] at neg; contradiction)
  obtain ⟨u,w⟩ := g.visits z r
  rw [(g.at_visit w).2.2,if_pos p] at neg
  obtain ⟨a,b,eq⟩ := (h.minus _ w.1).mp neg
  subst u
  refine ⟨a,b,lt_or_eq_of_le (show firstDay y e (slot k a) ≤ i from csInf_le'
    (s := {j | visit y e (slot k a) j}) w) |>.resolve_left ?_⟩
  intro lt
  obtain ⟨j,u,v,q⟩ := m.1 _ lt
  have f := g.first w.1
  obtain ⟨d,t'⟩ := g.visits ((g.at_visit f).1.trans_le u) (v.trans r)
  have eq : d = slot k a := by
    rcases lt_trichotomy d (slot k a) with c|c|c
    · exact ((not_lt_of_ge u) (visit.order g.mem t' f c)).elim
    · exact c
    · exact (v.asymm (visit.order g.mem w t' c)).elim
  subst d
  have v' := (g.at_visit t').2.2
  rw [if_pos p,neg,Word.sym,if_pos (show j < (word y).len from v.trans r)] at v'
  rw [s] at q
  cases z : (word y).plus j <;> simp [z] at v' q

theorem Long.count (h : Long e k t) (g : Appended x y e) (p : x < y) (u : Ends x) :
    phi y = phi x + t := by
  rw [phi,← Word.rank_count,← u.rank g.pref]
  refine Word.rank_interval g.lt.le le_rfl (fun a => firstDay y e (slot k a)) ?_ ?_
    (fun _ => h.all_markers g p)
  · intro a r
    have v := g.at_visit (g.first ((slot_inc k r).trans_eq h.len.symm))
    exact ⟨v.1.le,v.2.1,h.marker g p r⟩
  · intro a b r l
    exact visit.order g.mem (g.first ((slot_inc k (r.trans l)).trans_eq h.len.symm))
      (g.first ((slot_inc k l).trans_eq h.len.symm)) (slot_inc k r)

theorem Long.extend (h : Long e k t) (a : high x (succ k)) (b : Ends x) :
    high (x+e.val) k ∧ Ends (x+e.val) ∧ phi (x+e.val) = phi x + t := by
  obtain ⟨p,q⟩ := append a h.level (y := e.val) (.inl rfl)
  have l := lt_add_of_pos_right x e.pos
  exact ⟨q,h.ends p l,h.count p l b⟩

theorem Long.single (h : Long e k t) : high e.val k ∧ Ends e.val ∧ phi e.val = t := by
  simpa only [phi_zero,zero_add] using h.extend (high.zero _) Ends.zero

theorem unbounded (xi : Ordinal.{u}) :
    ∃ x y : Surreal.{u}, phi y < phi x ∧ crosses (phi x) (phi y) ∧
      phi x + phi y + xi < phi (x+y) := by
  let d := succ xi
  let e := succ d
  have hd : IsLimit (omega0 ^ d) := isLimit_opow_left isLimit_omega0 (Ordinal.succ_pos _).ne'
  have he : IsLimit (omega0 ^ e) := isLimit_opow_left isLimit_omega0 (Ordinal.succ_pos _).ne'
  obtain ⟨a,r⟩ := long_exists (succ (succ 0)) he
  obtain ⟨b,s⟩ := long_exists (succ 0) he
  obtain ⟨c,t⟩ := long_exists 0 hd
  obtain ⟨p,q,h⟩ := r.single
  obtain ⟨u,v,l⟩ := s.extend p q
  have ac := (t.extend (p.mono (le_succ _)) q).2.2
  have abc := (t.extend u v).2.2
  refine ⟨a.val+c.val,b.val,?_⟩
  rw [add_right_comm a.val c.val b.val,ac,abc,l,h,s.single.2.2]
  have m : 1 < omega0 ^ d := one_lt_omega0.trans_le (omega0_le_of_isLimit hd)
  have n : 1 < omega0 ^ e := one_lt_omega0.trans_le (omega0_le_of_isLimit he)
  have g := interleaved xi
  change (headTail 1 e < headTail 1 e + headTail 1 d ∧
    crosses (headTail 1 e + headTail 1 d) (headTail 1 e) ∧
    headTail 1 e + headTail 1 d + headTail 1 e + xi <
      headTail 1 e + headTail 1 e + headTail 1 d) at g
  rwa [headTail,headTail,Nat.cast_one,add_omega0_opow m,add_omega0_opow n] at g

end Dissertation.B045.Scale
