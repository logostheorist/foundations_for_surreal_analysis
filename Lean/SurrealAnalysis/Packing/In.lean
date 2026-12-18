import SurrealAnalysis.Packing.Out
/-! Find the input days paying for a term and its upper ancestors.
At a nondyadic boundary the preceding coefficient itself supplies them. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y z t : Surreal.{u}} {d e f : Scale.{u}} {i j c : O.{u}} {p : Days.{u}}

theorem fullPays (a : e ∈ active x) : W e ≤ weight (length x) (full x e) :=
  slotCost (term_prefix e x) (term_dom a) (size_of_term x e) (e.strict.shorter x)

theorem repeated (R : Surreal.{u} → Prop) (h : ∃ u, R u) (bd : ∀ u, R u → length u ≤ c)
    (next : ∀ u, R u → ∃ v, R v ∧ u ≼ v ∧ Dom d.val (v-u) ∧ Dom (v-u) d.val ∧
      ∀ i, span u v i → p i) : W d < weight c p := by
  obtain ⟨u,hu⟩ := h
  have step (u : Subtype R) : ∃ v : Subtype R, u.val ≼ v.val ∧ Dom d.val (v.val-u.val) ∧
      Dom (v.val-u.val) d.val ∧ ∀ i, span u.val v.val i → p i := by
    obtain ⟨v,hv,g⟩ := next _ u.property
    exact ⟨⟨v,hv⟩,g⟩
  choose F hf using step
  let s : ℕ → Subtype R := Nat.rec ⟨u,hu⟩ (fun _ w => F w)
  let f := fun n => length (s n).val
  have inc : Monotone f := monotone_nat_of_le_succ fun n => (hf (s n)).1.1
  apply growsWeight inc (fun n => bd _ (s n).property)
  intro n
  obtain ⟨a,b,g,k⟩ := hf (s n)
  exact (slotCost a b g (bd _ (F (s n)).property)).trans (wmono (fun i l q => ⟨l,k _ q,q⟩))

theorem nonDyadicPays (a : e ∈ active x) (h : ¬dyadic (coeff x e)) :
    W e < weight (length x) (full x e) := by
  let R := fun u => Between x e u ∧ length u < length (e.strict.trunc x) ∧
    e.weak.mem (u-head x e) ∧ e.strict.Simple (u-head x e)
  have r : R (head x e) := by
    refine ⟨⟨reflP _,term_prefix e x⟩,grows a,?_⟩
    rw [_root_.sub_self]
    exact ⟨e.weak.zero,fun t _ => by rw [length_zero]; exact Ordinal.zero_le _⟩
  apply repeated R ⟨_,r⟩ (fun _ k => k.2.1.le.trans (e.strict.shorter _))
  rintro u ⟨v,w,l,m⟩
  obtain ⟨s,t,_,_,sp,tp,sl,tl,st,_,n,k,es,et⟩ := bracketing_paths a h w 0
  have ex : ∃ y, y ≼ e.strict.trunc x ∧ y ≠ e.strict.trunc x ∧ length u < length y ∧
      e.weak.mem (y-head x e) ∧ e.strict.Simple (y-head x e) := by
    rcases st with b|b
    · exact ⟨s,sp,sl.ne,b,by rw [es,add_sub_cancel_left]; exact grid_weak _ _ _,
        by rw [es,add_sub_cancel_left]; exact simple_int _ _ _⟩
    exact ⟨t,tp,tl.ne',b,by rw [et,add_sub_cancel_left]; exact grid_weak _ _ _,
      by rw [et,add_sub_cancel_left]; exact simple_int _ _ _⟩
  obtain ⟨y,s,b,j,g,q⟩ := ex
  have uy := common_prefix v.2 s j.le
  have end' := shorter s b
  have eq : y-u = y-head x e + -(u-head x e) := by abel
  refine ⟨y,⟨⟨chain_prefix v.1 uy,s⟩,end',g,q⟩,uy,?_,?_,fun _ t =>
    ⟨v.1.1.trans t.1,t.2.trans end'⟩⟩
  · apply dominates_nonzero (e := e) _ (sub_ne_zero.mpr fun r => j.ne (congrArg length r.symm))
    rw [eq]; exact e.strict.simple_sum q (e.strict.simple_neg m)
  · rw [eq]; exact e.weak.add g (e.weak.neg l)

theorem highSpan (a : e ∈ active x) (l : e.val < d.val)
    (u : At x e d y) (v : At x e d z) (h : span y z i) : high x d i := by
  obtain ⟨t,eq,p⟩ := day _ h.2.le
  have q := chain_prefix p v.1.2
  have r := common_prefix u.1.2 q (h.1.trans_eq eq.symm)
  have ne : t-head x e ≠ 0 := fun w => u.nonzero (sub_eq_zero.mpr
    (prefix_unique (chain_prefix r (by rw [sub_eq_zero.mp w]; exact reflP _)) (reflP _)
      ((r.1.trans_eq (congrArg length (sub_eq_zero.mp w))).antisymm u.1.1.1)))
  obtain ⟨f,g,k⟩ := exists_scale ne
  have b : At x e f t := ⟨⟨chain_prefix u.1.1 r,q⟩,g,k⟩
  have same : d = f := by
    by_contra diff
    exact lt_asymm (At.ancestor a u b r.1 diff).2 (At.ancestor a b v p.1 (Ne.symm diff)).2
  exact ⟨e,a,t,l,same.symm ▸ b,eq⟩

theorem shiftedParts (h : d.val ≼ t) (pos : 0 < t) (s : d.strict.mem t)
    {n : ℕ} (a : Gap (d.part n - t) x) {j : ℕ} (l : n < j) :
    x ≼ (x+d.part j) ∧ (x+d.part j) ≼ (x+t) := by
  have dec : StrictAnti d.part := strictAnti_nat_of_succ_lt fun i =>
    by linarith only [d.double_part i,d.part_pos (i+1)]
  have lt := dec l
  have v := dec.antitone (show n+1 ≤ j from l)
  have u := part_interval h pos s j
  refine ⟨a.to_prefix ?_,a.translate ⟨u.1,le_rfl,fun _ v w => u.2.2 _ v (w.trans u.2.1)⟩
    (by linarith)⟩
  rw [add_sub_cancel_left,abs_of_pos (d.part_pos _)]
  have w := tiny_part s j
  rw [abs_of_pos pos] at w
  linarith [d.double_part n]

theorem upperDays (a : e ∈ active x) (l : e.val < d.val) (b : d.val ≼ e.val)
    (eq : head x e = d.strict.trunc x) (dy : dyadic (coeff x d)) :
    W d < weight (length x) (high x d) := by
  have g := chain_prefix b (e.simplest (abs_pos.mpr a)
    ((Dom.of_le (abs_abs _).le).trans (size_of_term x e)) ((term_dom a).trans (Dom.of_le (abs_abs _).ge)))
  have sm := d.strict.smaller (abs_abs _).le (nest l _ (size_of_term x e))
  obtain ⟨n,k,c⟩ := dy
  have gap := gap_grid x d n k g (abs_pos.mpr a) sm
  rw [← (Scale.grid x d n k).mpr c,finish,← eq] at gap
  let V := fun j => head x e + orient (term x e) (d.part j)
  have att (j : ℕ) (hj : n < j) : At x e d (V j) := by
    unfold V orient
    split
    next p =>
      rw [abs_of_pos p] at g sm gap
      have u := shiftedParts g p sm gap hj
      rw [finish] at u
      exact ⟨u,by rw [add_sub_cancel_left]; exact ⟨small_part _ _,part_dom _ _⟩⟩
    next p =>
      have r := lt_of_le_of_ne (le_of_not_gt p) (show term x e ≠ 0 from a)
      rw [abs_of_neg r] at g sm gap
      have u := shiftedParts g (neg_pos.mpr r) sm gap.neg hj
      have t := reverse_prefix u.1
      have w := reverse_prefix u.2
      rw [neg_neg,neg_add_rev,neg_neg,add_comm] at t
      rw [neg_add_rev,neg_neg,add_comm,neg_add_rev,neg_neg,neg_neg,add_comm (term x e),finish] at w
      refine ⟨⟨t,w⟩,?_⟩
      rw [add_sub_cancel_left]
      exact ⟨d.weak.neg (small_part _ _),(part_dom _ _).trans (Dom.of_le (abs_neg _).ge)⟩
  apply repeated (fun y => ∃ j > n, y = V j) ⟨_,n+1,Nat.lt_succ_self _,rfl⟩
  · rintro u ⟨j,hj,rfl⟩
    exact (att j hj).1.2.1.trans (e.strict.shorter _)
  rintro u ⟨j,hj,rfl⟩
  have t := att j hj
  have w := att (j+1) (Nat.lt_succ_of_lt hj)
  have diff : |V (j+1)-V j| = d.part (j+1) := by
    unfold V orient
    rw [add_sub_add_left_eq_sub]
    split
    · rw [show d.part (j+1)-d.part j = -d.part (j+1) by linarith [d.double_part j],
        abs_neg,abs_of_pos (d.part_pos _)]
    rw [neg_sub_neg,show d.part j-d.part (j+1) = d.part (j+1) by linarith [d.double_part j],
      abs_of_pos (d.part_pos _)]
  have pref : V j ≼ V (j+1) := by
    apply common_prefix t.1.2 w.1.2
    by_contra! lt
    have m := disp_lt w.1 t.1 lt (.inr ⟨highLarge w l,highLarge t l⟩)
    unfold V orient at m
    simp only [add_sub_cancel_left,apply_ite abs,abs_neg,abs_of_pos (d.part_pos _),ite_self] at m
    exact m.not_le (half_prefix _ _).1
  refine ⟨_,⟨j+1,Nat.lt_succ_of_lt hj,rfl⟩,pref,?_,?_,fun i => highSpan a l t w⟩
  · exact (part_dom d (j+1)).trans (Dom.of_le (by rw [diff,abs_of_pos (d.part_pos _)]))
  exact (Dom.of_le (by rw [diff,abs_of_pos (d.part_pos _)])).trans (small_part d (j+1))

end Dissertation.B052
