import SurrealAnalysis.Packing.SignDays
/-! Bound each group of output days. -/
noncomputable section
universe u
namespace Dissertation.B052
open Ordinal Dissertation.B045 Dissertation.B045.Address Dissertation.B045.Scale
open Dissertation.B047 Dissertation.SurdReview
open Dissertation.B060 (length length_neg length_zero leading leading_mono leading_le_self rho)
open scoped NaturalOps
local infix:50 " ≼ " => Dissertation.B052.Pre

variable {x y z t : Surreal.{u}} {d e f : Scale.{u}} {i j c P : O.{u}}

theorem gridRoute (d : Scale.{u}) (n : ℕ) (k : ℤ) (nz : k*d.part n ≠ 0) :
    Route d |k*d.part n| := by
  cases k with
  | ofNat m =>
    have l : 0 < m := Nat.pos_of_ne_zero (fun a => nz (by simp [a]))
    simp only [Int.ofNat_eq_coe,Int.cast_natCast,abs_of_pos (mul_pos (Nat.cast_pos.mpr l) (d.part_pos n))]
    exact gridPositive d n m l
  | negSucc m =>
    have l : 0 < ((m+1:ℕ):Surreal.{u})*d.part n :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (d.part_pos _)
    rw [show (Int.negSucc m:Surreal.{u}) * d.part n = -(((m+1:ℕ):Surreal.{u})*d.part n) by
      simp [Int.cast_negSucc,add_mul],abs_neg,abs_of_pos l]
    exact gridPositive d n (m+1) (Nat.succ_pos _)

theorem bodyOrd (a : e ∈ active x) (v : Between x e y) (r : e.weak.mem (y-head x e))
    (route : Route e |y-head x e|) :
    weight (length x) (fun i => body x e i ∧ i < length y) ≤ W e := by
  let b := length |y-head x e|
  have le : weight (length x) (fun i => body x e i ∧ i < length y) ≤
      weight b (fun j => low e j ∨ span e.val |y-head x e| j) := by
    apply leading_mono
    apply embed (fun i j => ∃ t, Between x e t ∧ e.weak.mem (t-head x e) ∧
      length t = i ∧ length |t-head x e| = j)
    · rintro _ _ ⟨⟨_,t,p,rfl,_,w⟩,h⟩
      have m := disp_lt p v h (.inl ⟨w,r⟩)
      refine ⟨_,m,?_,t,p,w,rfl,rfl⟩
      rcases lt_or_ge (length |t-head x e|) (length e.val) with l|l
      · have s := common_prefix (disp p)
          (e.simplest (abs_pos.mpr a) ((Dom.of_le (abs_abs _).le).trans (size_of_term x e))
            ((term_dom a).trans (Dom.of_le (abs_abs _).ge))) l.le
        have u : |t-head x e| < e.val := lt_of_not_ge fun q =>
          l.not_le (e.first _ (e.pos.trans_le q) ((Dom.of_le (abs_abs _).le).trans w)
            (posDom e.pos.le q))
        exact .inl ⟨_,⟨s,u⟩,rfl⟩
      exact .inr ⟨l,m⟩
    rintro _ _ _ _ lt ⟨s,u,w,rfl,rfl⟩ ⟨t,p,q,rfl,rfl⟩
    exact disp_lt u p lt (.inl ⟨w,q⟩)
  refine le.trans ((wmerge (fun _ _ h => h)).trans (max_le (wmono ?_) (route.2 _)))
  rintro i _ ⟨t,s,rfl⟩
  exact ⟨shorter s.1 s.2.ne,t,s,rfl⟩

theorem bodyDyadic (a : e ∈ active x) (h : dyadic (coeff x e)) :
    weight (length x) (body x e) ≤ W e := by
  obtain ⟨n,k,r⟩ := h
  have u : e.strict.trunc x - head x e = k*e.part n := (Scale.grid x e n k).mpr r
  have b : Between x e (e.strict.trunc x) := ⟨term_prefix e x,reflP _⟩
  have g : Route e |e.strict.trunc x-head x e| := by
    rw [u]; exact gridRoute _ _ _ (u ▸ (show e.strict.trunc x-head x e ≠ 0 from a))
  exact (wmono (fun i hi p => ⟨hi,p,(bodyFull p).2⟩)).trans
    (bodyOrd a b (size_of_term x e) g)

theorem bodyBound (a : e ∈ active x) (pr : Principal (· ♯ ·) P) (l : W e < P) :
    weight (length x) (body x e) ≤ P := by
  by_cases h : dyadic (coeff x e)
  · exact (bodyDyadic a h).trans l.le
  apply (leading_le_self _).trans
  apply cofinalBound pr
  intro i _ p
  obtain ⟨u,v,pu,pv,hu,hv,_,_,t,_,n,k,eu,ev⟩ := bracketing_paths a h (bodyFull p).2 0
  have step (b : Surreal.{u}) (j : ℤ) (e' : b = head x e+j*e.part n)
      (r : Path (unitPoint x e) b) (s : b ≼ e.strict.trunc x) :
      weight (length x) (fun i => body x e i ∧ i < length b) ≤ W e := by
    have u := chain_prefix (unit_at a).1.1 r.prefix
    have nz : b ≠ head x e := fun q => (unit_at a).nonzero (sub_eq_zero.mpr
      (prefix_unique (chain_prefix r.prefix (by rw [q]; exact reflP _)) (reflP _)
        ((r.prefix.1.trans_eq (congrArg length q)).antisymm (unit_at a).1.1.1)))
    have g : b-head x e = j*e.part n := by rw [e',add_sub_cancel_left]
    refine bodyOrd a ⟨u,s⟩ ?_ ?_
    · rw [g]; exact grid_weak _ _ _
    · rw [g]; exact gridRoute _ _ _ (g ▸ sub_ne_zero.mpr nz)
  rcases t with t|t
  · exact ⟨_,fun _ j p => ⟨p,j.trans t⟩,(step u _ eu pu hu).trans_lt l⟩
  exact ⟨_,fun _ j p => ⟨p,j.trans t⟩,(step v _ ev pv hv).trans_lt l⟩

theorem highLarge (g : At x e d y) (l : e.val < d.val) :
    ¬e.weak.mem (y-head x e) := fun k => smaller l (g.2.2.trans k)

theorem highBound (pr : Principal (· ♯ ·) P) (l : W d < P) (x : Surreal.{u}) :
    weight (length x) (high x d) ≤ P := by
  apply (leading_le_self _).trans
  apply cofinalBound pr
  rintro _ _ ⟨e,a,y,h,g,rfl⟩
  obtain ⟨n,t⟩ := not_forall.mp (mt (confined (d := d)) (fun r => r g.2.2))
  have w := le_of_not_gt t
  have u := (highUp a g h).1
  have z := chain_prefix u (e.simplest (abs_pos.mpr a)
    ((Dom.of_le (abs_abs _).le).trans (size_of_term x e)) ((term_dom a).trans (Dom.of_le (abs_abs _).ge)))
  have sm := d.strict.smaller (abs_abs _).le (nest h _ (size_of_term x e))
  have r := part_prefix z (abs_pos.mpr a) sm n
  have b : length |y-head x e| ≤ length (d.part n) := by
    by_contra! lt
    have q := common_prefix r (disp g.1) lt.le
    have v := tiny_part sm n
    rw [abs_abs] at v
    have j := w.lt_of_ne (fun eq => lt.ne (congrArg length eq))
    exact v.asymm (prefix_lt q (disp g.1) j)
  refine ⟨fun i => high x d i ∧ i < length y,fun _ t p => ⟨p,t⟩,lt_of_le_of_lt ?_ l⟩
  have route := gridPositive d n 1 one_pos
  rw [Nat.cast_one,one_mul] at route
  apply le_trans _ (route.2 (length (d.part n)))
  apply leading_mono
  apply embed (fun i j => ∃ v, At x e d v ∧ length v = i ∧ length |v-head x e| = j)
  · rintro _ _ ⟨⟨f,k,v,m,o,rfl⟩,lt⟩
    have eq := highUnique a g h k o m
    subst f
    have s := (disp_lt o.1 g.1 lt (.inr ⟨highLarge o h,highLarge g h⟩)).trans_le b
    exact ⟨_,s,⟨o.initial.1,s⟩,v,o,rfl,rfl⟩
  rintro _ _ _ _ lt ⟨v,s,rfl,rfl⟩ ⟨t,m,rfl,rfl⟩
  exact disp_lt s.1 m.1 lt (.inr ⟨highLarge s h,highLarge m h⟩)

end Dissertation.B052
