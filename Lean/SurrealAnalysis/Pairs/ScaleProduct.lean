import SurrealAnalysis.Pairs.ProductCut
noncomputable section
universe u
namespace Dissertation.B047
open Dissertation.B045 Dissertation.B045.Address
open Dissertation.B060 (length length_neg)
variable {x y a b : Surreal.{u}} {e f : Scale.{u}}

theorem times (d : Dom a x) (h : Dom b y) : Dom (a*b) (x*y) := by
  obtain ⟨n,hn⟩ := d
  obtain ⟨m,hm⟩ := h
  refine ⟨n*m,?_⟩
  rw [abs_mul,abs_mul,Nat.cast_mul,mul_mul_mul_comm]
  exact mul_le_mul hn hm (abs_nonneg _) (hn.trans' (abs_nonneg _))

theorem cancelDom (p : 0 < x) (h : Dom (a*x) (b*x)) : Dom a b := by
  obtain ⟨n,hn⟩ := h
  rw [abs_mul,abs_mul,abs_of_pos p,← mul_assoc] at hn
  exact ⟨n,(mul_le_mul_iff_of_pos_right p).mp hn⟩

theorem posDom (p : 0 ≤ a) (h : a ≤ b) : Dom a b :=
  Dom.of_le (by rw [abs_of_nonneg p,abs_of_nonneg (p.trans h)]; exact h)

theorem domNeg (h : Dom a x) : Dom (-a) x := by
  unfold Dom; rw [abs_neg]; exact h

theorem tinyLower (l : length a < length e.val) (h : a < e.val) (n : ℕ) :
    n * a < e.val := by
  rcases le_or_gt a 0 with q|q
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) q).trans_lt e.pos
  apply lt_of_not_ge
  intro u
  exact l.not_le (e.first _ q (posDom q.le h.le)
    ⟨n, by rw [abs_of_pos q,abs_of_pos e.pos]; exact u⟩)

theorem hugeUpper (l : length a < length e.val) (h : e.val < a) :
    ¬ Dom (a-e.val) e.val := by
  intro d
  have t := d.add (Dom.refl _)
  rw [sub_add_cancel] at t
  exact l.not_le (e.first _ (e.pos.trans h) t (posDom e.pos.le h.le))

theorem lowerGap (l : length a < length e.val) (h : a < e.val) :
    Dom e.val (e.val-a) := by
  refine ⟨2,?_⟩
  rw [abs_of_pos e.pos,abs_of_pos (sub_pos.mpr h)]
  have u := tinyLower l h 2
  norm_num at u ⊢
  linarith

theorem belowTiny (l : length a < length e.val) (h : a < e.val)
    (r : length b < length f.val) (g : b < f.val) (n : ℕ) :
    n * (a*f.val + e.val*b - a*b) < e.val*f.val := by
  have u : (2:Surreal) * n * a < e.val := by
    simpa using tinyLower l h (2*n)
  have v : (2:Surreal) * n * b < f.val := by
    simpa using tinyLower r g (2*n)
  have m := mul_lt_mul_of_pos_right u f.pos
  have k := mul_lt_mul_of_pos_left v e.pos
  rcases le_total a 0 with t|t
  · have w := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (mul_nonpos_of_nonpos_of_nonneg t (sub_nonneg.mpr g.le))
    linarith [mul_pos e.pos f.pos]
  rcases le_total b 0 with s|s
  · have w := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) s)
    linarith [mul_pos e.pos f.pos]
  linarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg t s)]

theorem firstProduct (e f : Scale.{u}) (t : Surreal.{u}) (p : 0 < t)
    (d : Dom t (e.val*f.val)) (g : Dom (e.val*f.val) t) :
    length (e.val*f.val) ≤ length t := by
  have pos := mul_pos e.pos f.pos
  apply le_of_not_gt
  intro short
  rcases le_total t (e.val*f.val) with lt|lt
  · obtain ⟨z,hz⟩ := separator lt
    have l := (hz.2.2 t le_rfl lt).trans_lt short
    have u := hz.2.1.lt_of_ne fun eq => l.ne (congrArg length eq)
    obtain ⟨a,b,ha,hb,w,⟨s,r⟩|⟨s,r⟩⟩ := lower_product u
      ⟨le_rfl,hz.2.1,fun y q v => hz.2.2 y (hz.1.trans q) v⟩
    · obtain ⟨n,hn⟩ := g
      rw [abs_of_pos pos,abs_of_pos p] at hn
      exact (belowTiny ha s hb r n).not_le (hn.trans
        (mul_le_mul_of_nonneg_left (hz.1.trans w) (Nat.cast_nonneg n)))
    · have left := lt_of_not_ge (fun q : a-e.val ≤ e.val =>
        hugeUpper ha s (posDom (sub_nonneg.mpr s.le) q))
      have right := lt_of_not_ge (fun q : b-f.val ≤ f.val =>
        hugeUpper hb r (posDom (sub_nonneg.mpr r.le) q))
      linarith [mul_lt_mul_of_pos_right left f.pos,mul_lt_mul_of_pos_left right (e.pos.trans left),hz.1]
  · obtain ⟨z,hz⟩ := separator lt
    have l := (hz.2.2 t lt le_rfl).trans_lt short
    have u := hz.1.lt_of_ne fun eq => l.ne (congrArg length eq.symm)
    have m : Minimal (-z) (-(e.val*f.val)) (-z) :=
      reverse ⟨hz.1,le_rfl,fun y q v => hz.2.2 y q (v.trans hz.2.1)⟩
    rw [← neg_mul] at m
    obtain ⟨a,b,ha,hb,w,v⟩ := lower_product (by rw [neg_mul]; exact neg_lt_neg u) m
    rw [length_neg] at ha
    have da : length (-a) < length e.val := by rw [length_neg]; exact ha
    rcases v with ⟨s,r⟩|⟨s,r⟩
    · have q : e.val < -a := lt_neg.mpr s
      have h := posDom (mul_pos (sub_pos.mpr q) (sub_pos.mpr r)).le
        (show (-a-e.val)*(f.val-b) ≤ t by linarith [hz.2.1])
      exact hugeUpper da q (cancelDom f.pos ((times (Dom.refl (-a-e.val))
        (lowerGap hb r)).trans (h.trans d)))
    · have q : -a < e.val := neg_lt.mpr s
      have h := posDom (mul_pos (sub_pos.mpr q) (sub_pos.mpr r)).le
        (show (e.val- -a)*(b-f.val) ≤ t by linarith [hz.2.1])
      have k := (times (lowerGap da q) (Dom.refl (b-f.val))).trans (h.trans d)
      rw [mul_comm e.val,mul_comm e.val] at k
      exact hugeUpper hb r (cancelDom e.pos k)

def scaleProduct (e f : Scale.{u}) : Scale.{u} :=
  ⟨e.val*f.val,mul_pos e.pos f.pos,firstProduct e f⟩

end Dissertation.B047
