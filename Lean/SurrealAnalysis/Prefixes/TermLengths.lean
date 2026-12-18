import SurrealAnalysis.Prefixes.SupportBlocks

/-! Length of the residual of a convex additive truncation. All ordinals
here are actual birthdays. No sign-run length formula is assumed. -/
noncomputable section
universe u
namespace Dissertation.SurdReview
open Ordinal Dissertation.B045 Dissertation.B045.Scale Dissertation.B045.Address
open Dissertation.B060 (length length_neg length_zero length_add_le)
open Dissertation.B047
open scoped NaturalOps

local notation:50 a " ≼ " b:51 => Word.Prefix (word a) (word b)

private theorem day_lt {a b : Surreal.{u}} (p : a ≼ b) (h : a ≠ b) :
    length a < length b :=
  lt_of_le_of_ne p.1 (fun e => h (prefix_unique p ⟨le_rfl,fun _ _ => rfl⟩ e))

private theorem abs_day (x : Surreal.{u}) : length |x| = length x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,length_neg]

/-- The interval of prefixes from a grid step to its half can be
translated starting at the endpoint with the larger birthday. -/
private theorem midpoint_cost (d : Scale.{u}) (n : ℕ) (k : ℤ)
    (big : length (d.part n) ≤ length (k*d.part n + d.part n)) :
    length (d.part (n+1)) ≤ length (k*d.part n + d.part (n+1)) := by
  let a := (k:Surreal.{u}) * d.part n
  let P := fun t : Surreal.{u} => (d.part n ≼ t) ∧ (t ≼ d.part (n+1))
  have h := d.double_part n
  have b := d.double_part (n+1)
  have c := d.part_pos (n+2)
  have gp := (gap_trim c (d.part_dom _) (show d.part (n+2) ≤ d.part n by linarith)).int k
  have bounds {t} (u : P t) : d.part (n+1) ≤ t ∧ t ≤ d.part n := by
    have top : t ≤ d.part n := le_of_not_gt fun v =>
      (not_lt_of_ge (by linarith : d.part (n+1) ≤ d.part n) (prefix_lt u.1 u.2 v))
    refine ⟨le_of_not_gt (fun l => ?_),top⟩
    have pos : 0 < t := by
      have z : (0:Surreal.{u}) ≼ d.part n := min_prefix (.inl
        ⟨le_rfl,(d.part_pos n).le,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩)
      exact prefix_lt z u.1 (d.part_pos _)
    apply (day_lt u.2 l.ne).not_le
    by_cases m : Dom d.val t
    · exact (trimmed pos m l.le).2.2 _ le_rfl (by linarith)
    · have base : d.val ≼ d.part n := by
        clear * - d n
        induction n with
        | zero => rw [part_zero]; exact ⟨le_rfl,fun _ _ => rfl⟩
        | succ j ih => exact chain_prefix ih (half_prefix _ _)
      exact (part_prefix (chain_prefix base u.1) pos m (n+1)).1
  have move {s t} (v : P s) (w : P t) (st : s ≼ t) : (a+s) ≼ (a+t) := by
    have le : t ≤ s := le_of_not_gt fun l => not_lt_of_ge (bounds v).1 (prefix_lt st w.2 l)
    exact gp.translate (min_right st le) (by linarith only [h,b,c,(bounds v).2,(bounds w).1])
  have cost : ∀ i : Ordinal.{u}, ∀ t, length (a+t) = i → P t → length t ≤ i := by
    intro i
    induction i using Ordinal.induction with
    | h i ih =>
      intro t e u
      have start : length (d.part n) ≤ i :=
        big.trans ((move ⟨⟨le_rfl,fun _ _ => rfl⟩,half_prefix _ _⟩ u u.1).1.trans_eq e)
      by_contra! lt
      obtain ⟨s,r,st⟩ := day t lt.le
      have v : P s := ⟨common_prefix u.1 st (start.trans_eq r.symm),chain_prefix st u.2⟩
      have ne : s ≠ t := fun eq => lt.ne (r.symm.trans (congrArg length eq))
      have j := (day_lt (move v u st) (fun eq => ne (add_left_cancel eq))).trans_eq e
      exact j.not_le (r.symm.trans_le (ih _ j _ rfl v))
  exact cost _ _ rfl ⟨half_prefix _ _,⟨le_rfl,fun _ _ => rfl⟩⟩

private theorem grid_cost (d : Scale.{u}) (n : ℕ) (k : ℤ) :
    length (d.part n) ≤ max (length (k*d.part n)) (length (((k+1:ℤ):Surreal.{u})*d.part n)) := by
  induction n generalizing k with
  | zero =>
    rw [part_zero]
    by_cases h : k = 0
    · simp [h]
    refine le_max_of_le_left ?_
    rw [← abs_day ((k:Surreal.{u})*d.val)]
    have p : 0 < |(k:Surreal.{u})*d.val| := abs_pos.mpr (mul_ne_zero (by exact_mod_cast h) d.pos.ne')
    apply d.first _ p
    · exact (Dom.of_le (abs_abs _).le).trans (by simpa using d.grid_weak 0 k)
    · apply Dom.of_le
      rw [abs_abs,abs_mul,abs_of_pos d.pos]
      exact le_mul_of_one_le_left d.pos.le (by exact_mod_cast (show 1 ≤ |k| by rw [abs_eq_max_neg]; omega))
  | succ n ih =>
    have odd (j : ℤ) :
        length (d.part (n+1)) ≤ length (((2*j+1:ℤ):Surreal.{u})*d.part (n+1)) := by
      have h := d.double_part n
      rcases le_max_iff.mp (ih j) with l|l
      · have q := midpoint_cost d n (-(j+1)) (by
          rw [show ((-(j+1):ℤ):Surreal.{u})*d.part n+d.part n = -(j*d.part n) by push_cast; ring,
            length_neg]; exact l)
        rw [← length_neg (((2*j+1:ℤ):Surreal.{u})*d.part (n+1))]
        convert q using 2
        push_cast
        rw [← h]; ring
      · rw [Int.cast_add,Int.cast_one,add_mul,one_mul] at l
        convert midpoint_cost d n j l using 2
        push_cast
        rw [← h]; ring
    rcases show k = 2*(k/2)+1 ∨ k+1 = 2*(k/2)+1 by omega with h|h
    · exact le_max_of_le_left (by rw [h]; exact odd _)
    · exact le_max_of_le_right (by rw [h]; exact odd _)


private theorem odd_cost (d : Scale.{u}) (n : ℕ) (j : ℤ) :
    length (d.part (n+1)) ≤ length (j*d.part n + d.part (n+1)) := by
  rcases le_max_iff.mp (grid_cost d n j) with l|l
  · have q := midpoint_cost d n (-(j+1)) (by
      rw [show ((-(j+1):ℤ):Surreal.{u})*d.part n+d.part n = -(j*d.part n) by push_cast; ring,
        length_neg]; exact l)
    rw [← length_neg (j*d.part n + d.part (n+1))]
    convert q using 2
    push_cast
    rw [← d.double_part n]; ring
  · rw [Int.cast_add,Int.cast_one,add_mul,one_mul] at l
    exact midpoint_cost d n j l

private theorem early_grid (d : Scale.{u}) (n : ℕ) (p : Surreal.{u})
    (lt : length (term p d) < length (d.part n)) :
    ∃ k : ℤ, term p d = k*d.part n := by
  let k := ⌊coeff p d * 2^n⌋
  rcases (Int.floor_le (coeff p d * 2^n)).eq_or_lt with e|e
  · exact ⟨k,(grid p d n k).mpr e.symm⟩
  have r : coeff p d * 2^n < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hz : d.coordinate (term p d) = coeff p d := by
    change coeff _ _ = _
    rw [term_coeff,if_pos rfl]
  have pos : (0 : ℝ) < 2^n := by positivity
  have a := (coord_pos (d.weak.sub (size_of_term p d) (grid_weak d n k)) (by
    rw [map_sub,hz,sub_pos]
    exact lt_of_mul_lt_mul_right (by rw [grid_coord]; exact e) pos.le)).1
  have b := (coord_pos (d.weak.sub (grid_weak d n (k+1)) (size_of_term p d)) (by
    rw [map_sub,hz,sub_pos]
    exact lt_of_mul_lt_mul_right (by rw [grid_coord,Int.cast_add,Int.cast_one]; exact r) pos.le)).1
  obtain ⟨l,u⟩ := inside_grid k n (pure p d) (sub_pos.mp a) (sub_pos.mp b)
  exact False.elim (lt.not_le ((grid_cost d n k).trans (max_le l.1 u.1)))

private theorem early_even (d : Scale.{u}) (n : ℕ) (p : Surreal.{u})
    (lt : length (term p d) < length (d.part (n+1))) :
    ∃ k : ℤ, term p d = k*d.part n := by
  obtain ⟨j,hj⟩ := early_grid d _ p lt
  rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with h|h
  · refine ⟨j/2,hj.trans ?_⟩
    conv => lhs; lhs; rw [h]
    push_cast
    rw [← d.double_part n]; ring
  · apply False.elim
    apply lt.not_le
    rw [hj,h]
    convert odd_cost d n (j/2) using 2
    push_cast
    rw [← d.double_part n]; ring


private theorem positive_residual {H : Ball.{u}} {p z : Surreal.{u}}
    (hp : H.Simple p) (hz : H.mem z) (pos : 0 < z)
    (ih : ∀ y : Surreal.{u}, length y < length (p+z) → ∀ K : Ball.{u},
      length (y - K.trunc y) ≤ length y) :
    length z ≤ length (p+z) := by
  have pp : p ≼ (p+z) := H.initial hp (by rw [sub_add_cancel_left]; exact H.neg hz)
  have l := day_lt pp (lt_add_of_pos_right _ pos).ne
  by_contra! bad
  obtain ⟨r,er,pr⟩ := day z bad.le
  have ne : r ≠ z := fun e => bad.ne (er.symm.trans (congrArg length e))
  have translate_bad (K : Ball.{u}) (a : K.Simple p) (b : K.mem r) (c : K.mem z) : False := by
    have v := day_lt (Ball.translate a b c pr) (fun e => ne (add_left_cancel e))
    have h := ih _ v K
    rw [K.unique a (by rw [sub_add_cancel_left]; exact K.neg b),add_sub_cancel_left,er] at h
    exact v.not_le h
  have outside : ¬H.mem r := fun h => translate_bad H hp h hz
  have gt : z < r := by
    have u : (0:Surreal.{u}) ≼ z := min_prefix (.inl
      ⟨le_rfl,pos.le,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩)
    have v := common_prefix u pr (by change length _ ≤ _; rw [length_zero]; exact Ordinal.zero_le _)
    have rp : 0 ≤ r := le_of_not_gt fun t => pos.asymm (prefix_gt v pr t)
    exact lt_of_not_ge fun t => outside (H.smaller (by
      rw [abs_of_nonneg rp,abs_of_pos pos]; exact t) hz)
  have rp := pos.trans gt
  obtain ⟨d,dr,rd⟩ := exists_scale rp.ne'
  have drp := chain_prefix (simplest d rp dr rd) pr
  have sub (t) (h : H.mem t) : d.strict.mem t := by
    intro a
    obtain ⟨n,u⟩ := dr.trans a
    have m : H.mem (n*t) := by
      clear u
      induction n with
      | zero => simpa using H.zero
      | succ n hn => rw [Nat.cast_succ,add_mul,one_mul]; exact H.add hn h
    exact outside (H.smaller (by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:Surreal.{u}) ≤ n)]; exact u) m)
  have sm := sub z hz
  have eq : d.strict.trunc p = p := by
    by_contra e
    let t := p - d.strict.trunc p
    have nt : ¬ H.mem t := by
      intro h
      have a := H.unique hp (x := d.strict.trunc p) h
      have b := H.same (x := d.strict.trunc p) (fun y hy => d.strict.simple p y (sub _ hy))
      exact e (b.symm.trans a)
    have lo : z ≤ |t| := le_of_not_gt fun h =>
      nt (H.smaller (by rw [abs_of_pos pos]; exact h.le) hz)
    have hi : |t| ≤ r := by
      rw [← abs_of_pos rp]
      exact le_of_not_gt fun h => (d.strict.symm (d.strict.close p)) (rd.trans (Dom.of_le h.le))
    have cost := (min_right pr gt.le).2.2 _ lo hi
    rw [abs_day,er] at cost
    exact l.not_le (cost.trans (ih _ l _))
  have nonzero : term p d ≠ 0 := by
    intro h
    rw [term,eq,sub_eq_zero] at h
    exact translate_bad d.weak (by rw [h]; exact d.weak.simple _) dr (d.incl _ sm)
  have short : length (term p d) < length r := by
    rw [term,eq,er]
    exact (ih _ l _).trans_lt l
  obtain ⟨n,hn⟩ := not_forall.mp (mt (confined (d := d) (z := r)) (fun g => g rd))
  rw [abs_of_pos rp,not_lt] at hn
  have large : length r ≤ length (d.part n) :=
    (min_right pr gt.le).2.2 _ (by simpa only [abs_of_pos pos] using (tiny_part sm n).le) hn
  cases n with
  | zero =>
    rw [part_zero] at large
    have t := d.first _ (abs_pos.mpr nonzero)
      ((Dom.of_le (abs_abs _).le).trans (size_of_term p d))
      ((term_dom (show d ∈ active p from nonzero)).trans (Dom.of_le (abs_abs _).ge))
    rw [abs_day] at t
    exact short.not_le (large.trans t)
  | succ n =>
    obtain ⟨k,hk⟩ := early_even d n p (short.trans_le large)
    have base : head p d + k*d.part n = p := by rw [← hk,finish,eq]
    have gp := gap_grid p d n k drp pos sm
    rw [base] at gp
    have low := tiny_part sm (n+1)
    rw [abs_of_pos pos] at low
    have u := part_interval drp pos sm (n+1)
    have pre : (p+d.part (n+1)) ≼ (p+z) :=
      gp.translate ⟨low.le,le_rfl,fun _ i j => u.2.2 _ i (j.trans u.2.1)⟩
        (by linarith only [d.double_part n,d.part_pos (n+1)])
    have v := day_lt pre (fun e => low.ne' (add_left_cancel e))
    have cost := ih _ v d.weak
    rw [term,eq] at hk
    rw [Ball.trunc_add,d.weak.trunc_zero (d.small_part _),add_zero,add_sub_right_comm,hk] at cost
    exact v.not_le (er.symm.trans_le (large.trans ((odd_cost d n k).trans cost)))

theorem residual_length (x : Surreal.{u}) (H : Ball.{u}) :
    length (x - H.trunc x) ≤ length x := by
  suffices ∀ i : Ordinal.{u}, ∀ x, length x = i → ∀ K : Ball.{u},
      length (x - K.trunc x) ≤ length x from this _ x rfl H
  intro i
  induction i using Ordinal.induction with
  | h i ih =>
    intro x e K
    have aux (s : Surreal.{u}) (a : length s = i) (p z : Surreal.{u}) (t : p+z = s)
        (hp : K.Simple p) (hz : K.mem z) (h : 0 < z) : length z ≤ length s := by
      rw [← t]
      apply positive_residual hp hz h
      intro y l
      rw [t,a] at l
      exact ih _ l y rfl
    rcases lt_trichotomy (x-K.trunc x) 0 with l|l|l
    · rw [← length_neg (x-K.trunc x),← length_neg x]
      exact aux _ (by rwa [length_neg]) _ _ (by abel) (K.simple_neg (K.simple x))
        (K.neg (K.symm (K.close x))) (neg_pos.mpr l)
    · rw [l,length_zero]; exact Ordinal.zero_le _
    · exact aux x e _ _ (add_sub_cancel _ _) (K.simple x) (K.symm (K.close x)) l

/-- van den Dries and Ehrlich 4.2(2), also for inactive terms. -/
theorem term_length (x : Surreal.{u}) (d : Scale.{u}) : length (term x d) ≤ length x := by
  have h := residual_length (d.strict.trunc x) d.weak
  rw [Ball.coarsen_cut d.incl] at h
  exact h.trans (d.strict.shorter x)


theorem finite_sum_length {I : Type*} (s : Finset I) (f : I → Surreal.{u}) (D : Ordinal.{u})
    (bd : ∀ i ∈ s, length (f i) ≤ D) : length (∑ i ∈ s, f i) ≤ D ⨳ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s ne ih =>
    rw [Finset.sum_insert ne,Finset.card_insert_of_not_mem ne,Nat.cast_succ,nmul_add_one,nadd_comm]
    exact (length_add_le _ _).trans (nadd_le_nadd (bd _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => bd _ (Finset.mem_insert_of_mem hj))))

theorem fiber_length {x y : Surreal.{u}} (p : PairLength x y) (d : Scale.{u}) :
    length (term (x*y) d) ≤ (length x ⨳ length y) ⨳ (finite_fiber x y d).toFinset.card := by
  rw [collected]
  apply finite_sum_length
  intro k hk
  have m := (finite_fiber x y d).mem_toFinset.mp hk
  exact (p _ m.1 _ m.2.1).trans ((nmul_le_nmul_right (term_length _ _) _).trans
    (nmul_le_nmul_left (term_length _ _) _))

theorem product_support_length (x y : Surreal.{u}) : nu (x*y) ≤ length x ⨳ length y :=
  (nu_mul x y).trans ((nmul_le_nmul_right (support_shorter x) _).trans
    (nmul_le_nmul_left (support_shorter y) _))

/-- Corollary 4.3 with Proposition 3.6 as the only external estimate. -/
theorem weak_length {x y : Surreal.{u}} (p : PairLength x y) :
    length (x*y) ≤ omega0 ⨳ (length x ⨳ length x) ⨳ (length y ⨳ length y) := by
  have h := support_length (x*y) ((length x ⨳ length y) ⨳ omega0) (fun d _ =>
    (fiber_length p d).trans (nmul_le_nmul_left (nat_lt_omega0 _).le _))
  refine (h.trans (nmul_le_nmul_right (product_support_length x y) _)).trans_eq ?_
  rw [nmul_comm _ omega0, ← nmul_assoc, nmul_comm _ omega0, nmul_assoc,
    ← nmul_assoc (length x ⨳ length y),nmul_assoc (length x) (length y) (length x),
    nmul_comm (length y) (length x),← nmul_assoc (length x),nmul_assoc (length x ⨳ length x),
    nmul_assoc omega0]

end Dissertation.SurdReview

namespace Dissertation.SurdReview
open Ordinal Dissertation.B045 Dissertation.B045.Scale Dissertation.B045.Address Dissertation.B047
open Dissertation.B060 (length length_zero le_length)
open scoped NaturalOps

def ScaleEstimate (d e : Scale.{u}) : Prop :=
  length (d.val * e.val) ≤ length d.val ⨳ length e.val

/-- The coefficient-lifting implication in vdDEhr00, Lemma 3.5.
Simple modulo the strict ball and in the weak ball means a pure term. -/
def CoefficientLift : Prop := ∀ d e : Scale.{u}, ScaleEstimate d e →
  ∀ a b, d.strict.Simple a → d.weak.mem a → e.strict.Simple b → e.weak.mem b →
    length (a*b) ≤ length a ⨳ length b

private theorem scale_pos_day (e : Scale.{u}) : 0 < length e.val := by
  by_contra! l
  have h := le_length e.val
  rw [l.antisymm (Ordinal.zero_le _),B049.emb_zero] at h
  exact e.pos.not_le h

private theorem scale_step {e f d : Scale.{u}} {t : Surreal.{u}}
    (lift : CoefficientLift.{u}) (pt : 0 < t) (a : Dom t d.val) (b : Dom d.val t)
    (ih : ∀ g : Scale.{u}, length g.val < length e.val → ScaleEstimate g f)
    (h : lower e f d ∨ upper e f d)
    (pref : (word t).Prefix (word (e.val*f.val))) :
    length t < length e.val ⨳ length f.val := by
  have cost (g : Scale.{u}) (l : length g.val < length e.val)
      (u : Surreal.{u}) (m : g.strict.Simple u) (v : g.weak.mem u)
      (r : length u < length e.val) :
      length (u*f.val) < length e.val ⨳ length f.val := by
    have s := pure f.val f
    rw [self_term] at s
    exact (lift g f (ih g l) u f.val m v s (Dom.refl _)).trans_lt
      (nmul_lt_nmul_of_pos_right r (scale_pos_day _))
  rcases h with ⟨g,l,lt,hg⟩|⟨g,l,lt,hg⟩
  · obtain ⟨j,v⟩ := interval_scale lt.le
    have jl := (v.2.2 _ le_rfl lt.le).trans_lt l
    have je := v.2.1.lt_of_ne (fun eq => jl.ne (congrArg length eq))
    have m := min_prefix (Or.inl (show Minimal j.val e.val j.val from
      ⟨le_rfl,je.le,fun _ i k => v.2.2 _ (v.1.trans i) k⟩))
    obtain ⟨n,hn⟩ := a
    rw [abs_of_pos pt,abs_of_pos d.pos] at hn
    have x := (mul_le_mul_of_nonneg_left (hg.trans
      (mul_le_mul_of_nonneg_right v.1 f.pos.le)) (Nat.cast_nonneg n))
    rw [← mul_assoc] at x
    have y := tinyLower jl je n
    have w := day_lt (nat_prefix m e.pos (smaller je) n) y.ne
    have z := cost j jl (n*j.val) (by simpa using simple_int j 0 n)
      (by simpa using grid_weak j 0 n) w
    have hi := mul_lt_mul_of_pos_right y f.pos
    exact ((min_left pref ((hn.trans x).trans hi.le)).2.2 _ (hn.trans x) hi.le).trans_lt z
  · obtain ⟨j,v⟩ := interval_scale lt.le
    have jl := (v.2.2 _ lt.le le_rfl).trans_lt l
    have je := v.1.lt_of_ne (fun eq => jl.ne (congrArg length eq.symm))
    have m := min_prefix (Or.inr (show Minimal e.val j.val j.val from
      ⟨je.le,le_rfl,fun _ i k => v.2.2 _ i (k.trans v.2.1)⟩))
    have sm : j.strict.mem e.val := smaller je
    have ok : ¬ (scaleProduct j f).strict.mem t := by
      intro no
      have w := (mul_le_mul_of_nonneg_right v.2.1 f.pos.le).trans hg
      exact no ((posDom (mul_pos j.pos f.pos).le w).trans b)
    obtain ⟨n,hn⟩ := not_forall.mp (mt (confined (d := scaleProduct j f) (z := t)) ok)
    rw [abs_of_pos pt,not_lt,Scale.part] at hn
    change Surreal.powHalf n * (j.val*f.val) ≤ t at hn
    rw [← mul_assoc,← Scale.part] at hn
    have y := tiny_part sm n
    rw [abs_of_pos e.pos] at y
    have w := day_lt (part_prefix m e.pos sm n) y.ne'
    have z := cost j jl _ (simple_part j n) (small_part j n) w
    have lo := mul_lt_mul_of_pos_right y f.pos
    exact ((min_right pref (lo.le.trans hn)).2.2 _ lo.le hn).trans_lt z

theorem scale_estimate (lift : CoefficientLift.{u}) (e f : Scale.{u}) :
    ScaleEstimate e f := by
  generalize hm : length e.val ♯ length f.val = m
  induction m using Ordinal.induction generalizing e f with
  | h m ih =>
    unfold ScaleEstimate
    by_contra! l
    obtain ⟨t,r,p⟩ := day _ l.le
    have lt := r.trans_lt l
    have pos : 0 < t := by
      have u : (0:Surreal.{u}) < e.val*f.val := mul_pos e.pos f.pos
      have z : (word 0).Prefix (word (e.val*f.val)) := min_prefix (.inl
        ⟨le_rfl,u.le,fun _ _ _ => by rw [length_zero]; exact Ordinal.zero_le _⟩)
      have a := nmul_lt_nmul_of_pos_right (scale_pos_day e) (scale_pos_day f)
      rw [zero_nmul] at a
      have h : length (0:Surreal.{u}) < length t := by rw [r,length_zero]; exact a
      rcases lt_trichotomy t 0 with q|q|q
      · exact (u.asymm (prefix_gt (common_prefix z p h.le) p q)).elim
      · exact (h.ne (congrArg length q.symm)).elim
      · exact q
    obtain ⟨d,a,b⟩ := exists_scale pos.ne'
    have u := chain_prefix (simplest d pos a b) p
    have opt : (lower e f d ∨ upper e f d) ∨ (lower f e d ∨ upper f e d) := by
      rcases lt_trichotomy d.val (e.val*f.val) with h|h|h
      · exact (lower_cut h (min_left u h.le)).imp Or.inl Or.inl
      · exact False.elim (((d.first _ pos a b).trans_lt lt).ne (congrArg length h))
      · exact (upper_cut h (min_right u h.le)).imp Or.inr Or.inr
    rcases opt with h|h
    · exact r.not_lt (scale_step lift pos a b
        (fun g k => ih _ ((nadd_lt_nadd_right k _).trans_eq hm) g f rfl) h p)
    · rw [mul_comm] at p
      rw [nmul_comm] at r
      exact r.not_lt (scale_step lift pos a b (fun g k =>
        ih _ ((nadd_lt_nadd_right k _).trans_eq ((nadd_comm _ _).trans hm)) g e rfl) h p)

theorem pair_length (lift : CoefficientLift.{u}) (x y : Surreal.{u}) : PairLength x y :=
  fun e _ f _ => lift e f (scale_estimate lift e f) _ _ (pure x e) (size_of_term _ _)
    (pure y f) (size_of_term _ _)

end Dissertation.SurdReview
