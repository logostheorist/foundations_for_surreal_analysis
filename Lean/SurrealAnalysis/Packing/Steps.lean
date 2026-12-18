import SurrealAnalysis.Packing.Packing
/-! A scale's lower prefixes measure the cost of a step on its dyadic grid. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
abbrev Pre (x y : Surreal) := Word.Prefix (word x) (word y)
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y z t v : Surreal.{u}} {d e : Scale.{u}} {i j c : O.{u}} {p q : Days.{u}}

theorem reflP (x : Surreal) : x ≼ x := ⟨le_rfl, fun _ _ => rfl⟩
theorem shorter (h : x ≼ y) (ne : x ≠ y) : length x < length y :=
  lt_of_le_of_ne h.1 fun u => ne (prefix_unique h (reflP _) u)

theorem lowerDay (h : x ≼ z) (k : y ≼ z) (a : x < z) (b : y < z) :
    length x < length y ↔ x < y := by
  constructor
  · intro l
    have u := common_prefix h k l.le
    exact lt_of_not_ge fun r => a.not_le (prefix_gt u k (r.lt_of_ne
      (fun s => l.ne (congrArg length s.symm)))).le
  intro l
  exact lt_of_not_ge fun r => b.not_le (prefix_gt (common_prefix k h r) h l).le

def Slot (d : Scale) (t : Surreal) := t ≼ d.val ∧ t < d.val
def low (d : Scale) (i : O) := ∃ t, Slot d t ∧ length t = i
def W (d : Scale) := weight (length d.val) (low d)

theorem slotZero (d : Scale) : Slot d 0 :=
  ⟨min_prefix (.inl ⟨le_rfl,d.pos.le,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩),d.pos⟩

theorem Slot.nn (s : Slot d t) : 0 ≤ t := le_of_not_gt fun h =>
  (d.pos.not_le (prefix_gt (min_prefix (Or.inr (show Address.Minimal t 0 0 from
    ⟨h.le,le_rfl,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩))) s.1 h).le)

theorem Slot.tiny (s : Slot d t) : d.strict.mem t := by
  intro h
  have n : t ≠ 0 := fun e => d.strict.zero (e ▸ h)
  exact (shorter s.1 s.2.ne).not_le (d.first _ (s.nn.lt_of_ne (Ne.symm n))
    (posDom s.nn s.2.le) h)

theorem wpos (d : Scale) : 0 < W d := by
  have a := slotZero d
  have h := (part (length d.val) (low d)).inside _ ⟨shorter a.1 a.2.ne,0,a,rfl⟩
  exact lt_of_le_of_ne (Ordinal.zero_le _) fun e =>
    h.not_le (((leading_zero _).mp e.symm).le.trans (Ordinal.zero_le _))

theorem slotShift (h : x ≼ y) (u : x < y) (k : Dom d.val (y-x)) (bnd : Dom (y-x) d.val) (s : Slot d t) :
    x ≼ (x+t) ∧ (x+t) ≼ y ∧ x+t < y := by
  have r : t < y-x := lt_of_not_ge fun l => s.tiny (k.trans (posDom (sub_pos.mpr u).le l))
  have m := min_left s.1 s.2.le
  have g : t ≼ (y-x) := by
    apply min_prefix
    left
    refine ⟨le_rfl,r.le,fun v a b => ?_⟩
    rcases le_total v d.val with l|l
    · exact m.2.2 _ a l
    exact (shorter s.1 s.2.ne).le.trans (d.first _ (d.pos.trans_le l)
      ((posDom (d.pos.le.trans l) b).trans bnd) (posDom d.pos.le l))
  have f := translate_inside (p := x) (r := y-x) (by rw [_root_.add_sub_cancel]; exact h) g s.nn r.le
  rw [_root_.add_sub_cancel] at f
  have l : x+t < y := by linarith
  exact ⟨common_prefix h f ((min_left h u.le).2.2 _ (le_add_of_nonneg_right s.nn) l.le),f,l⟩

def span (x y : Surreal) (i : O) := length x ≤ i ∧ i < length y
theorem negspan (x y : Surreal) : span (-x) (-y) = span x y := by
  funext i
  simp only [span,length_neg]

theorem slotCost (h : x ≼ y) (k : Dom d.val (y-x)) (bnd : Dom (y-x) d.val)
    (u : length y ≤ c) : W d ≤ weight c (span x y) := by
  suffices aux : ∀ a b : Surreal.{u}, a ≼ b → a < b → Dom d.val (b-a) →
      Dom (b-a) d.val → length b ≤ c → W d ≤ weight c (span a b) by
    rcases lt_trichotomy x y with l|l|l
    · exact aux x y h l k bnd u
    · rw [l,_root_.sub_self] at k
      exact (d.strict.zero k).elim
    · rw [← negspan]
      apply aux _ _ (reverse_prefix h) (neg_lt_neg l)
      · simpa only [neg_sub_neg,Dom,abs_sub_comm x y] using k
      · simpa only [neg_sub_neg,Dom,abs_sub_comm x y] using bnd
      · rwa [length_neg]
  intro a b g l r s f
  apply leading_mono
  apply embed (fun i j => ∃ t, Slot d t ∧ length t = i ∧ length (a+t) = j)
  · rintro _ _ ⟨t,st,rfl⟩
    obtain ⟨m,n,o⟩ := slotShift g l r s st
    exact ⟨_,(shorter n o.ne).trans_le f,⟨m.1,shorter n o.ne⟩,t,st,rfl,rfl⟩
  rintro _ _ _ _ h ⟨t,st,rfl,rfl⟩ ⟨w,sw,rfl,rfl⟩
  obtain ⟨_,m,n⟩ := slotShift g l r s st
  obtain ⟨_,o,p⟩ := slotShift g l r s sw
  exact (lowerDay m o n p).mpr (add_lt_add_left ((lowerDay st.1 sw.1 st.2 sw.2).mp h) _)


def Safe (a x : Surreal) := ∀ t, |t-x| ≤ a → length x ≤ length t

theorem Safe.neg {a : Surreal} (h : Safe a x) : Safe a (-x) := by
  intro t u
  rw [length_neg,← length_neg t]
  apply h
  rwa [show -t-x = -(t- -x) by abel,abs_neg]

theorem Safe.add {a : Surreal} (h : Safe a x) (g : Safe a y) : Safe a (x+y) := by
  intro t ht
  obtain ⟨s,m⟩ := separator (show min t (x+y) ≤ max t (x+y) from min_le_max)
  have b := m.2.2 t (min_le_left _ _) (le_max_left _ _)
  have l := m.1
  have r := m.2.1
  rw [abs_le] at ht
  rcases lt_trichotomy s (x+y) with u|u|u
  · have q : t ≤ s := (min_le_iff.mp l).resolve_right u.not_le
    rcases below_add u ⟨le_rfl,u.le,fun _ v w => m.2.2 _ (l.trans v) (w.trans (le_max_right _ _))⟩ with
      ⟨v,i,j,k⟩|⟨v,i,j,k⟩
    · exact (i.not_le (h _ (abs_le.mpr ⟨by linarith,by linarith⟩))).elim
    · exact (i.not_le (g _ (abs_le.mpr ⟨by linarith,by linarith⟩))).elim
  · rwa [u] at b
  · have q : s ≤ t := (le_max_iff.mp r).resolve_right u.not_le
    rcases above_add u ⟨u.le,le_rfl,fun _ v w => m.2.2 _ ((min_le_right _ _).trans v) (w.trans r)⟩ with
      ⟨v,i,j,k⟩|⟨v,i,j,k⟩
    · exact (i.not_le (h _ (abs_le.mpr ⟨by linarith,by linarith⟩))).elim
    · exact (i.not_le (g _ (abs_le.mpr ⟨by linarith,by linarith⟩))).elim

theorem Safe.int {a : Surreal} (h : Safe a x) (k : ℤ) : Safe a (k*x) := by
  have n (j : ℕ) : Safe a (j*x) := by
    induction j with
    | zero => simp only [Nat.cast_zero,zero_mul]; exact fun _ _ => by rw [length_zero]; exact Ordinal.zero_le _
    | succ j ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ih.add h
  cases k with
  | ofNat j => simpa using n j
  | negSucc j => simpa [Int.cast_negSucc,add_mul] using (n (j+1)).neg

theorem slotBack (g : y ≼ z) (a : x ≤ y) (b : y < z)
    {n : ℕ} {k : ℤ} (ex : x = k*d.part n) (ez : z-x = d.part n) : Slot d (y-x) := by
  rcases a.eq_or_lt with rfl|l
  · rw [_root_.sub_self]; exact slotZero _
  have u := sub_pos.mpr l
  have lt : y-x < d.part n := (sub_lt_sub_right b x).trans_eq ez
  have le : d.part n ≤ d.val := by
    clear * - n d
    induction n with
    | zero => simp
    | succ n ih => linarith [d.double_part n,d.part_pos (n+1)]
  obtain ⟨w,m⟩ := separator (lt.le.trans le)
  have sw : Slot d w := by
    refine ⟨min_prefix (.inl ⟨le_rfl,m.2.1,fun _ a b => m.2.2 _ (m.1.trans a) b⟩),
      m.2.1.lt_of_ne ?_⟩
    intro eq
    rw [eq] at m
    have cut : Address.Minimal (y-x) (d.part n + d.part n - (y-x)) (d.part n) := by
      by_cases v : Dom d.val (y-x)
      · exact trimmed u v lt.le
      exact part_interval (min_prefix (.inr m)) u v _
    have s : Safe (d.part n - (y-x)) (d.part n) := by
      intro t h
      rw [abs_le] at h
      exact cut.2.2 t (by linarith) (by linarith)
    have t := s.int (k+1)
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← ex,← ez,_root_.add_sub_cancel] at t
    exact (shorter g b.ne).not_le (t _ (abs_le.mpr ⟨by linarith,by linarith⟩))
  have v : w < d.part (n+1) := by simpa only [abs_of_nonneg sw.nn] using tiny_part sw.tiny (n+1)
  have j := (gap_trim (d.part_pos (n+1)) (d.part_dom _) (show d.part (n+1) ≤ d.part n by
      linarith [d.double_part n,d.part_pos (n+1)])).int k
  rw [← ex] at j
  have f := j.translate (show Address.Minimal (y-x) w w from
    ⟨m.1,le_rfl,fun _ a b => m.2.2 _ a (b.trans m.2.1)⟩) (by linarith [d.double_part n])
  rw [_root_.add_sub_cancel] at f
  have eq := prefix_unique f (reflP y) (f.1.antisymm ((min_left g b.le).2.2 _
    (by linarith [m.1]) (by linarith [d.double_part n,d.part_pos (n+1)])))
  rwa [show y-x = w by linarith]

theorem stepBound (h : Solid x z) {n : ℕ} {k : ℤ} (ex : x = k*d.part n)
    (ez : |z-x| = d.part n) (c : O) : weight c (span x z) ≤ W d := by
  suffices aux : ∀ a b : Surreal.{u}, Solid a b → a < b → ∀ k : ℤ, a = k*d.part n →
      b-a = d.part n → weight c (span a b) ≤ W d by
    rcases lt_or_gt_of_ne h.2.1 with l|l
    · rw [abs_of_pos (sub_pos.mpr l)] at ez
      exact aux _ _ h l k ex ez
    rw [← negspan]
    exact aux _ _ h.neg (neg_lt_neg l) (-k) (by rw [Int.cast_neg,neg_mul,← ex])
      (by rw [neg_sub_neg,← ez,abs_of_neg (sub_neg.mpr l),neg_sub])
  intro a b s l m e r
  apply leading_mono
  apply embed (fun i j => ∃ t, t ≼ b ∧ t < b ∧ Slot d (t-a) ∧ length t = i ∧ length (t-a) = j)
  · intro i _ hi
    obtain ⟨t,et,p⟩ := day _ hi.2.le
    have u := common_prefix s.1 p (hi.1.trans_eq et.symm)
    have w := (s.2.2 t u p).1 l
    have tb := w.lt_of_ne fun eq => hi.2.ne (et.symm.trans (congrArg length eq))
    have at' : a ≤ t := le_of_not_gt fun q => l.asymm (prefix_gt u p q)
    have a' := slotBack p at' tb e r
    exact ⟨_,shorter a'.1 a'.2.ne,⟨_,a',rfl⟩,t,p,tb,a',et,rfl⟩
  rintro _ _ _ _ lt ⟨t,u,v,w,rfl,rfl⟩ ⟨t',u',v',w',rfl,rfl⟩
  exact (lowerDay w.1 w'.1 w.2 w'.2).mpr (sub_lt_sub_right ((lowerDay u u' v v').mp lt) _)
end Dissertation.B052
